#!/usr/bin/env node
/**
 * gen-valid.mjs — Automated translation-validation certificate generator.
 *
 * Parses a TypeScript source file in LemmaScript's core imperative subset
 * (independently of LemmaScript's IR/lowering!), extracts:
 *   1. The deep-embedded `TSCore.Stmt` AST,
 *   2. Lightweight hints (`//@ type x nat`, `//@ requires`, `//@ invariant`),
 * and combines them with the existing LemmaScript-generated Velvet files
 * (`.def.lean`, `.proof.lean`, plus optional `.types.lean` / `.spec.lean`) to
 * emit a self-contained `Generated/<Name>Valid.lean` proof file checked by Lean 4.
 *
 * Usage:
 *   node tools/gen-valid.mjs [exampleName ...]
 *   (defaults to: clamp arraySum linearSearch maxElement isSorted binarySearch)
 *   Set LEMMASCRIPT_DIR to override the default ../LemmaScript checkout path.
 */

import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const rootDir = path.resolve(__dirname, "..");
const lsDir = process.env.LEMMASCRIPT_DIR
  ? path.resolve(process.env.LEMMASCRIPT_DIR)
  : path.resolve(rootDir, "..", "LemmaScript");
const lsExamplesDir = path.join(lsDir, "examples");
const outDir = path.join(rootDir, "Generated");

// ── 1. Lexer & Recursive-Descent Parser for TSCore Subset ───────────────────

function tokenize(src) {
  const tokens = [];
  let i = 0;
  while (i < src.length) {
    const ch = src[i];
    if (/\s/.test(ch)) { i++; continue; }
    // Block comments /* ... */
    if (ch === "/" && src[i + 1] === "*") {
      const end = src.indexOf("*/", i + 2);
      if (end < 0) throw new Error("Unterminated block comment");
      i = end + 2;
      continue;
    }
    // Line comments (capture `//@ ...` annotations!)
    if (ch === "/" && src[i + 1] === "/") {
      const nl = src.indexOf("\n", i + 2);
      const end = nl < 0 ? src.length : nl;
      const text = src.slice(i + 2, end).trim();
      if (text.startsWith("@")) {
        tokens.push({ kind: "annot", value: text.slice(1).trim() });
      }
      i = end;
      continue;
    }
    // Multi-char operators
    const three = src.slice(i, i + 3);
    if (three === "===" || three === "!==") {
      tokens.push({ kind: "op", value: three });
      i += 3;
      continue;
    }
    const two = src.slice(i, i + 2);
    if (["<=", ">=", "&&", "||", "=="].includes(two)) {
      tokens.push({ kind: "op", value: two });
      i += 2;
      continue;
    }
    // Single-char punctuation / operators
    if ("(){}[];:,.+-*/<>!=".includes(ch)) {
      tokens.push({ kind: ch, value: ch });
      i++;
      continue;
    }
    // Integer literal
    if (/[0-9]/.test(ch)) {
      let j = i;
      while (j < src.length && /[0-9]/.test(src[j])) j++;
      tokens.push({ kind: "num", value: Number(src.slice(i, j)) });
      i = j;
      continue;
    }
    // Identifier / keyword
    if (/[A-Za-z_$]/.test(ch)) {
      let j = i;
      while (j < src.length && /[A-Za-z0-9_$]/.test(src[j])) j++;
      const word = src.slice(i, j);
      tokens.push({ kind: "ident", value: word });
      i = j;
      continue;
    }
    throw new Error(`Unexpected character in TS source: ${JSON.stringify(ch)} at offset ${i}`);
  }
  tokens.push({ kind: "eof", value: "" });
  return tokens;
}

class Parser {
  constructor(tokens) {
    this.tokens = tokens;
    this.pos = 0;
  }
  peek(offset = 0) { return this.tokens[this.pos + offset] ?? { kind: "eof", value: "" }; }
  next() { return this.tokens[this.pos++]; }
  collectAnnots() {
    const annots = [];
    while (this.peek().kind === "annot") annots.push(this.next().value);
    return annots;
  }
  expect(kind, value) {
    const t = this.next();
    if (t.kind !== kind || (value !== undefined && t.value !== value)) {
      throw new Error(`Expected ${kind}${value ? `(${value})` : ""}, got ${t.kind}(${t.value})`);
    }
    return t;
  }
  matchIdent(word) {
    if (this.peek().kind === "ident" && this.peek().value === word) {
      this.next();
      return true;
    }
    return false;
  }

  parseFile() {
    const funcs = [];
    while (true) {
      this.collectAnnots();
      if (this.peek().kind === "eof") break;
      funcs.push(this.parseFunction());
    }
    return funcs;
  }

  parseType() {
    const base = this.expect("ident").value;
    if (this.peek().kind === "[") {
      this.expect("[");
      this.expect("]");
      return `${base}[]`;
    }
    return base;
  }

  parseFunction() {
    this.matchIdent("export");
    this.expect("ident", "function");
    const name = this.expect("ident").value;
    this.expect("(");
    const params = [];
    if (this.peek().kind !== ")") {
      while (true) {
        const pname = this.expect("ident").value;
        this.expect(":");
        const ptype = this.parseType();
        params.push({ name: pname, tsType: ptype });
        if (this.peek().kind === ",") this.next();
        else break;
      }
    }
    this.expect(")");
    this.expect(":");
    const retType = this.parseType();
    this.expect("{");
    const fnAnnots = this.collectAnnots();
    const stmts = this.parseBlockBody();
    this.expect("}");
    return { name, params, retType, annots: fnAnnots, stmts };
  }

  parseBlockBody() {
    const stmts = [];
    while (this.peek().kind !== "}" && this.peek().kind !== "eof") {
      const annots = this.collectAnnots();
      if (this.peek().kind === "}" || this.peek().kind === "eof") break;
      stmts.push(this.parseStmt(annots));
    }
    return stmts;
  }

  parseBlockOrSingle() {
    if (this.peek().kind === "{") {
      this.expect("{");
      const bodyAnnots = this.collectAnnots();
      const stmts = this.parseBlockBody();
      this.expect("}");
      return { annots: bodyAnnots, stmts };
    }
    return { annots: [], stmts: [this.parseStmt([])] };
  }

  parseStmt(leadingAnnots) {
    const t = this.peek();
    if (t.kind === "ident" && (t.value === "let" || t.value === "const")) {
      const declKind = this.next().value;
      const name = this.expect("ident").value;
      if (this.peek().kind === ":") { this.next(); this.parseType(); }
      this.expect("=");
      const init = this.parseExpr();
      this.expect(";");
      return { kind: "letDecl", name, mutable: declKind === "let", init, annots: leadingAnnots };
    }
    if (t.kind === "ident" && t.value === "if") {
      this.next();
      this.expect("(");
      const cond = this.parseExpr();
      this.expect(")");
      const thn = this.parseBlockOrSingle().stmts;
      let els = [];
      if (this.matchIdent("else")) {
        els = this.parseBlockOrSingle().stmts;
      }
      return { kind: "ite", cond, thn, els };
    }
    if (t.kind === "ident" && t.value === "while") {
      this.next();
      this.expect("(");
      const cond = this.parseExpr();
      this.expect(")");
      const { annots, stmts } = this.parseBlockOrSingle();
      return { kind: "whileLoop", cond, annots, body: stmts };
    }
    if (t.kind === "ident" && t.value === "break") {
      this.next();
      this.expect(";");
      return { kind: "breakStmt" };
    }
    if (t.kind === "ident" && t.value === "return") {
      this.next();
      const expr = this.parseExpr();
      this.expect(";");
      return { kind: "ret", expr };
    }
    // Assignment: `x = expr;`
    if (t.kind === "ident" && this.peek(1).kind === "=") {
      const name = this.next().value;
      this.expect("=");
      const rhs = this.parseExpr();
      this.expect(";");
      return { kind: "assign", name, rhs };
    }
    throw new Error(`Unsupported TS statement starting at ${t.kind}(${t.value})`);
  }

  parseExpr() { return this.parseOr(); }
  parseOr() {
    let left = this.parseAnd();
    while (this.peek().kind === "op" && this.peek().value === "||") {
      this.next();
      left = { kind: "binop", op: "or", lhs: left, rhs: this.parseAnd() };
    }
    return left;
  }
  parseAnd() {
    let left = this.parseEq();
    while (this.peek().kind === "op" && this.peek().value === "&&") {
      this.next();
      left = { kind: "binop", op: "and", lhs: left, rhs: this.parseEq() };
    }
    return left;
  }
  parseEq() {
    let left = this.parseRel();
    while (this.peek().kind === "op" && (this.peek().value === "===" || this.peek().value === "!==")) {
      const op = this.next().value === "===" ? "eq" : "neq";
      left = { kind: "binop", op, lhs: left, rhs: this.parseRel() };
    }
    return left;
  }
  parseRel() {
    let left = this.parseAdd();
    while (
      (this.peek().kind === "<" || this.peek().kind === ">") ||
      (this.peek().kind === "op" && (this.peek().value === "<=" || this.peek().value === ">="))
    ) {
      const tok = this.next().value;
      const opMap = { "<": "lt", "<=": "le", ">": "gt", ">=": "ge" };
      left = { kind: "binop", op: opMap[tok], lhs: left, rhs: this.parseAdd() };
    }
    return left;
  }
  parseAdd() {
    let left = this.parseMul();
    while (this.peek().kind === "+" || this.peek().kind === "-") {
      const op = this.next().value === "+" ? "add" : "sub";
      left = { kind: "binop", op, lhs: left, rhs: this.parseMul() };
    }
    return left;
  }
  parseMul() {
    let left = this.parseUnary();
    while (this.peek().kind === "*" || this.peek().kind === "/") {
      const tok = this.next().value;
      left = { kind: "binop", op: tok === "*" ? "mul" : "rawDiv", lhs: left, rhs: this.parseUnary() };
    }
    return left;
  }
  parseUnary() {
    if (this.peek().kind === "-") {
      this.next();
      const inner = this.parseUnary();
      if (inner.kind === "intLit") return { kind: "intLit", value: -inner.value };
      return { kind: "unop", op: "neg", expr: inner };
    }
    if (this.peek().kind === "!") {
      this.next();
      return { kind: "unop", op: "not", expr: this.parseUnary() };
    }
    return this.parsePostfix();
  }
  parsePostfix() {
    let expr = this.parsePrimary();
    while (true) {
      if (this.peek().kind === ".") {
        this.next();
        const prop = this.expect("ident").value;
        if (expr.kind === "var" && expr.name === "Math" && prop === "floor") {
          this.expect("(");
          const arg = this.parseExpr();
          this.expect(")");
          if (arg.kind !== "binop" || arg.op !== "rawDiv") {
            throw new Error("Only Math.floor(a / b) is supported in TSCore");
          }
          expr = { kind: "binop", op: "floorDiv", lhs: arg.lhs, rhs: arg.rhs };
        } else if (prop === "length") {
          expr = { kind: "arrLen", arr: expr };
        } else {
          throw new Error(`Unsupported member access .${prop}`);
        }
      } else if (this.peek().kind === "[") {
        this.next();
        const idx = this.parseExpr();
        this.expect("]");
        expr = { kind: "arrIdx", arr: expr, idx };
      } else if (this.peek().kind === "(") {
        // Pure helper call (e.g. inside `sortedFrom` in binarySearch.ts; skipped when selecting main imperative fn)
        this.next();
        const args = [];
        if (this.peek().kind !== ")") {
          while (true) {
            args.push(this.parseExpr());
            if (this.peek().kind === ",") this.next();
            else break;
          }
        }
        this.expect(")");
        expr = { kind: "call", fn: expr, args };
      } else {
        break;
      }
    }
    return expr;
  }
  parsePrimary() {
    const t = this.peek();
    if (t.kind === "num") { this.next(); return { kind: "intLit", value: t.value }; }
    if (t.kind === "ident" && (t.value === "true" || t.value === "false")) {
      this.next();
      return { kind: "boolLit", value: t.value === "true" };
    }
    if (t.kind === "ident") { this.next(); return { kind: "var", name: t.value }; }
    if (t.kind === "(") {
      this.next();
      const inner = this.parseExpr();
      this.expect(")");
      return inner;
    }
    throw new Error(`Unsupported TS expression at ${t.kind}(${t.value})`);
  }
}

// ── 2. Emit TSCore Lean AST ─────────────────────────────────────────────────

function emitExprLean(e) {
  switch (e.kind) {
    case "var": return `(.var "${e.name}")`;
    case "intLit": return e.value < 0 ? `(.intLit (${e.value}))` : `(.intLit ${e.value})`;
    case "boolLit": return `(.boolLit ${e.value})`;
    case "binop":
      if (e.op === "rawDiv") throw new Error("Raw `/` outside Math.floor is not supported in TSCore");
      return `(.binop .${e.op} ${emitExprLean(e.lhs)} ${emitExprLean(e.rhs)})`;
    case "unop": return `(.unop .${e.op} ${emitExprLean(e.expr)})`;
    case "arrLen": return `(.arrLen ${emitExprLean(e.arr)})`;
    case "arrIdx": return `(.arrIdx ${emitExprLean(e.arr)} ${emitExprLean(e.idx)})`;
    default: throw new Error(`Cannot emit TSCore expr of kind ${e.kind}`);
  }
}

function emitStmtListLean(stmts) {
  if (stmts.length === 0) return ".skip";
  if (stmts.length === 1) return emitStmtLean(stmts[0]);
  return `(.seq ${emitStmtLean(stmts[0])} ${emitStmtListLean(stmts.slice(1))})`;
}

function emitStmtLean(s) {
  switch (s.kind) {
    case "letDecl": return `(.letDecl "${s.name}" ${emitExprLean(s.init)})`;
    case "assign": return `(.assign "${s.name}" ${emitExprLean(s.rhs)})`;
    case "ite": return `(.ite ${emitExprLean(s.cond)} ${emitStmtListLean(s.thn)} ${emitStmtListLean(s.els)})`;
    case "whileLoop": return `(.whileLoop ${emitExprLean(s.cond)} ${emitStmtListLean(s.body)})`;
    case "breakStmt": return ".breakStmt";
    case "ret": return `(.ret ${emitExprLean(s.expr)})`;
    default: throw new Error(`Cannot emit TSCore stmt of kind ${s.kind}`);
  }
}

// ── 3. Hint Extraction & Velvet Expression Rendering ────────────────────────

function parseAnnotations(annots) {
  const natVars = new Set();
  const requires = [];
  const invariants = [];
  for (const a of annots) {
    const typeMatch = a.match(/^type\s+([A-Za-z_]\w*)\s+nat$/);
    if (typeMatch) natVars.add(typeMatch[1]);
    else if (a.startsWith("requires ")) requires.push(a.slice("requires ".length).trim());
    else if (a.startsWith("invariant ")) invariants.push(a.slice("invariant ".length).trim());
  }
  return { natVars, requires, invariants };
}

function collectAssignedVars(stmts, acc = new Set()) {
  for (const s of stmts) {
    if (s.kind === "assign") acc.add(s.name);
    else if (s.kind === "ite") { collectAssignedVars(s.thn, acc); collectAssignedVars(s.els, acc); }
    else if (s.kind === "whileLoop") collectAssignedVars(s.body, acc);
  }
  return acc;
}

function hasBreak(stmts) {
  for (const s of stmts) {
    if (s.kind === "breakStmt") return true;
    if (s.kind === "ite" && (hasBreak(s.thn) || hasBreak(s.els))) return true;
  }
  return false;
}

function tsTypeToLean(tsType, isNat = false) {
  if (tsType === "number") return isNat ? "Nat" : "Int";
  if (tsType === "number[]") return "Array Int";
  if (tsType === "boolean") return "Bool";
  throw new Error(`Unsupported TS type: ${tsType}`);
}

function valWrap(leanExpr, leanType, arrLoc = 0) {
  if (leanType === "Int") return `.int ${leanExpr}`;
  if (leanType === "Nat") return `.int ↑${leanExpr}`;
  if (leanType === "Bool") return `.bool ${leanExpr}`;
  if (leanType === "Array Int") return `.arrRef ${arrLoc}`;
  throw new Error(`Unsupported Lean type: ${leanType}`);
}

/**
 * Extract simple arithmetic bounds predicates from `//@ requires` / `//@ invariant`
 * strings to inject as state-relation invariants (Sec. 3.5 / 4.1 of the paper).
 */
function extractBoundsHints(annots, varLookup) {
  const hints = [];
  const splitConj = (s) => s.split("&&").map((p) => p.trim());
  for (const raw of annots) {
    if (raw.includes("forall") || raw.includes("exists") || raw.includes("==>") || raw.includes("||") || raw.includes("sorted")) {
      continue;
    }
    for (const clause of splitConj(raw)) {
      const m = clause.match(/^(-?\d+|[A-Za-z_]\w*(?:\.length)?)\s*(<=|<|>=|>)\s*(-?\d+|[A-Za-z_]\w*(?:\.length)?)$/);
      if (!m) continue;
      const [, lhs, op, rhs] = m;
      const renderAtom = (a) => {
        if (/^-?\d+$/.test(a)) return a;
        if (a.endsWith(".length")) {
          const arrName = a.slice(0, -".length".length);
          const info = varLookup(arrName);
          return info ? `(${info.expr}.size : Int)` : null;
        }
        const info = varLookup(a);
        if (!info) return null;
        return info.ty === "Nat" ? `(${info.expr} : Int)` : info.expr;
      };
      const l = renderAtom(lhs);
      const r = renderAtom(rhs);
      if (l && r) {
        const leanOp = { "<=": "≤", "<": "<", ">=": "≥", ">": ">" }[op];
        hints.push(`(${l} ${leanOp} ${r})`);
      }
    }
  }
  return hints;
}

/**
 * Render a TS expression as a Lean/Velvet target expression given a scope mapping
 * variable names to `{ expr, ty }`.
 */
function renderVelvetExpr(e, scope, expectedTy = null) {
  switch (e.kind) {
    case "var": {
      const info = scope[e.name];
      if (!info) throw new Error(`Unbound var in target rendering: ${e.name}`);
      if (expectedTy === "Int" && info.ty === "Nat") return `(↑${info.expr} : Int)`;
      return info.expr;
    }
    case "intLit":
      return e.value < 0 ? `(${e.value} : Int)` : (expectedTy === "Nat" ? `(${e.value} : Nat)` : `(${e.value} : Int)`);
    case "boolLit": return e.value ? "true" : "false";
    case "arrLen": {
      const arr = renderVelvetExpr(e.arr, scope);
      return expectedTy === "Nat" ? `${arr}.size` : `(↑${arr}.size : Int)`;
    }
    case "arrIdx": {
      const arr = renderVelvetExpr(e.arr, scope);
      const idxTy = inferExprTy(e.idx, scope);
      if (idxTy === "Nat") {
        const idx = renderVelvetExpr(e.idx, scope, "Nat");
        return `${arr}[${idx}]!`;
      } else {
        const idx = renderVelvetExpr(e.idx, scope, "Int");
        return `${arr}[(${idx}).toNat]!`;
      }
    }
    case "binop": {
      const lTy = inferExprTy(e.lhs, scope);
      const rTy = inferExprTy(e.rhs, scope);
      const bothNat = (lTy === "Nat" && rTy === "Nat") || (expectedTy === "Nat" && (lTy === "Nat" || rTy === "Nat"));
      if (["add", "sub", "mul"].includes(e.op)) {
        const opSym = { add: "+", sub: "-", mul: "*" }[e.op];
        const useNat = e.op !== "sub" && bothNat;
        const t = useNat ? "Nat" : "Int";
        return `(${renderVelvetExpr(e.lhs, scope, t)} ${opSym} ${renderVelvetExpr(e.rhs, scope, t)})`;
      }
      if (e.op === "floorDiv") {
        return `(${renderVelvetExpr(e.lhs, scope, "Int")} / ${renderVelvetExpr(e.rhs, scope, "Int")})`;
      }
      if (["eq", "neq", "lt", "le", "gt", "ge"].includes(e.op)) {
        const opSym = { eq: "=", neq: "≠", lt: "<", le: "≤", gt: ">", ge: "≥" }[e.op];
        // Match Velvet's Nat vs Int comparison typing
        const natCmp = (lTy === "Nat" && (rTy === "Nat" || e.rhs.kind === "arrLen" || (e.rhs.kind === "intLit" && e.rhs.value >= 0))) ||
                       (rTy === "Nat" && (lTy === "Nat" || e.lhs.kind === "arrLen" || (e.lhs.kind === "intLit" && e.lhs.value >= 0)));
        const t = natCmp ? "Nat" : "Int";
        return `(${renderVelvetExpr(e.lhs, scope, t)} ${opSym} ${renderVelvetExpr(e.rhs, scope, t)})`;
      }
      throw new Error(`Unsupported binop in Velvet rendering: ${e.op}`);
    }
    default:
      throw new Error(`Unsupported expr in Velvet rendering: ${e.kind}`);
  }
}

function inferExprTy(e, scope) {
  if (e.kind === "var") return scope[e.name]?.ty ?? "Int";
  if (e.kind === "boolLit") return "Bool";
  if (e.kind === "intLit") return "Int";
  if (e.kind === "arrLen") return "Int";
  if (e.kind === "arrIdx") return "Int";
  if (e.kind === "binop") {
    if (e.op === "add" && (inferExprTy(e.lhs, scope) === "Nat" && (e.rhs.kind === "intLit" && e.rhs.value >= 0))) return "Nat";
    if (["eq", "neq", "lt", "le", "gt", "ge", "and", "or"].includes(e.op)) return "Bool";
    return "Int";
  }
  return "Int";
}

function mkTupleType(types) {
  if (types.length === 0) return "Unit";
  if (types.length === 1) return types[0];
  return types.join(" × ");
}

function mkTupleExpr(exprs) {
  if (exprs.length === 0) return "()";
  if (exprs.length === 1) return exprs[0];
  return `(${exprs.join(", ")})`;
}

function mkTupleProj(varName, idx, total) {
  if (total === 1) return varName;
  let cur = varName;
  for (let i = 0; i < idx; i++) cur = `${cur}.2`;
  if (idx < total - 1) cur = `${cur}.1`;
  return cur;
}

// ── 4. Proof Script Synthesis from AST + Hints ──────────────────────────────

function buildValidLean(exampleName) {
  const tsPath = path.join(lsExamplesDir, `${exampleName}.ts`);
  const defPath = path.join(lsExamplesDir, `${exampleName}.def.lean`);
  const proofPath = path.join(lsExamplesDir, `${exampleName}.proof.lean`);
  const typesPath = path.join(lsExamplesDir, `${exampleName}.types.lean`);
  const specPath = path.join(lsExamplesDir, `${exampleName}.spec.lean`);

  const tsSrc = readFileSync(tsPath, "utf8");
  const defSrc = readFileSync(defPath, "utf8");
  const proofSrc = readFileSync(proofPath, "utf8");
  const typesSrc = existsSync(typesPath) ? readFileSync(typesPath, "utf8") : "";
  const specSrc = existsSync(specPath) ? readFileSync(specPath, "utf8") : "";

  const funcs = new Parser(tokenize(tsSrc)).parseFile();
  const fn = funcs.find((f) => f.name === exampleName) ?? funcs[funcs.length - 1];
  const fnHints = parseAnnotations(fn.annots);

  // Clean embedded Velvet definitions/proofs (strip `import LemmaScript` / local imports)
  const stripImports = (s) =>
    s.split("\n")
      .filter((line) => !/^\s*import\s+/.test(line) && !/^\s*\/-/.test(line) && !/^\s*Generated by lsc/.test(line) && !/^\s*Do not edit/.test(line) && !/^\s*-\//.test(line))
      .join("\n")
      .trim();

  // Replace Mathlib's `Nat.le_induction` in binarySearch.spec.lean with Core Lean induction
  let cleanSpec = stripImports(specSrc);
  if (cleanSpec.includes("Nat.le_induction")) {
    cleanSpec = `theorem sortedFrom_step (arr : Array Int) (i : Nat) (h : i + 1 < arr.size)
    (hs : Pure.sortedFrom arr i = true) :
    arr[i]! ≤ arr[i + 1]! ∧ Pure.sortedFrom arr (i + 1) = true := by
  unfold Pure.sortedFrom at hs
  have hge : ¬ (i + 1 ≥ arr.size) := by omega
  simp [hge] at hs
  exact hs

theorem sortedFrom_suffix (arr : Array Int) (i j : Nat) (hij : i ≤ j)
    (hs : Pure.sortedFrom arr i = true) : Pure.sortedFrom arr j = true := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    exact hs
  | succ n ih =>
    by_cases heq : i = n + 1
    · subst heq; exact hs
    · have hprev := ih (by omega)
      by_cases hsz : n + 1 < arr.size
      · exact (sortedFrom_step arr n hsz hprev).2
      · unfold Pure.sortedFrom
        have hge : n + 1 + 1 ≥ arr.size := by omega
        simp [hge]

theorem sorted_mono (arr : Array Int) (hs : Pure.sorted arr = true) (i j : Nat)
    (hij : i ≤ j) : j < arr.size → arr[i]! ≤ arr[j]! := by
  induction j with
  | zero =>
    intro _
    have hi0 : i = 0 := by omega
    subst hi0
    exact Int.le_refl _
  | succ n ih =>
    intro hlt
    by_cases heq : i = n + 1
    · subst heq; exact Int.le_refl _
    · have h1 : arr[i]! ≤ arr[n]! := ih (by omega) (by omega)
      have h2 : arr[n]! ≤ arr[n + 1]! :=
        (sortedFrom_step arr n hlt (sortedFrom_suffix arr 0 n (Nat.zero_le n) hs)).1
      exact Int.le_trans h1 h2`;
  }

  const capName = exampleName[0].toUpperCase() + exampleName.slice(1);
  let nextArrLoc = 0;
  const paramSpecs = fn.params.map((p) => {
    const ty = tsTypeToLean(p.tsType, fnHints.natVars.has(p.name));
    const arrLoc = ty === "Array Int" ? nextArrLoc++ : null;
    return { name: p.name, ty, arrLoc };
  });
  const paramDeclStr = paramSpecs.map((p) => `(${p.name} : ${p.ty})`).join(" ");
  const paramArgStr = paramSpecs.map((p) => p.name).join(" ");
  const retLeanTy = tsTypeToLean(fn.retType);
  const paramRelClauses = (stVar) => {
    const out = [];
    for (const p of paramSpecs) {
      out.push(`${stVar}.env.get? "${p.name}" = some (${valWrap(p.name, p.ty, p.arrLoc)})`);
      if (p.ty === "Array Int") {
        out.push(`${stVar}.heap[${p.arrLoc}]? = some ${p.name}`);
      }
    }
    return out;
  };

  // Extract Velvet method requires/ensures count & expressions directly from defSrc
  const methodBlockMatch = defSrc.match(new RegExp(`method\\s+${fn.name}\\b[\\s\\S]*?\\n\\s*do\\b`));
  const methodHeader = methodBlockMatch ? methodBlockMatch[0] : "";
  const reqMatches = [...methodHeader.matchAll(/requires\s+\w+\s*:\s*\((.*)\s*:\s*Prop\)/g)].map((m) => m[1].trim());
  const ensMatches = [...methodHeader.matchAll(/ensures\s+\w+\s*:\s*\((.*)\s*:\s*Prop\)/g)].map((m) => m[1].trim());

  // Extract input precondition bounds hints (e.g. `arr.length > 0`)
  const paramScope = Object.fromEntries(paramSpecs.map((p) => [p.name, { expr: p.name, ty: p.ty }]));
  const reqBoundsHints = extractBoundsHints(fnHints.requires, (n) => paramScope[n]);

  // Analyze top-level statement structure: pre-decls, optional while/ifs, final return
  const whileIdx = fn.stmts.findIndex((s) => s.kind === "whileLoop");
  const astLean = emitStmtListLean(fn.stmts);

  let proofSection = "";
  const condSplits = [];

  if (whileIdx >= 0) {
    // ── Loop-based function (`linearSearch`, `maxElement`, `isSorted`, `binarySearch`) ──
    const preDecls = fn.stmts.slice(0, whileIdx);
    const whileStmt = fn.stmts[whileIdx];
    const postStmts = fn.stmts.slice(whileIdx + 1);
    if (postStmts.length !== 1 || postStmts[0].kind !== "ret") {
      throw new Error(`${exampleName}: expected single return after while loop`);
    }
    const retStmt = postStmts[0];

    // Collect mutable variables declared before the loop and reassigned inside it
    const reassigned = collectAssignedVars(whileStmt.body);
    const loopVars = [];
    const declTypes = {};
    for (const d of preDecls) {
      if (d.kind !== "letDecl") throw new Error(`${exampleName}: expected letDecl before while`);
      const isNat = fnHints.natVars.has(d.name);
      const ty = isNat ? "Nat" : (d.init.kind === "boolLit" ? "Bool" : "Int");
      declTypes[d.name] = ty;
      if (d.mutable && reassigned.has(d.name)) {
        loopVars.push({ name: d.name, ty });
      }
    }
    const loopSigma = mkTupleType(loopVars.map((v) => v.ty));
    const loopScope = (sVar) => {
      const sc = { ...paramScope };
      loopVars.forEach((v, idx) => {
        sc[v.name] = { expr: mkTupleProj(sVar, idx, loopVars.length), ty: v.ty };
      });
      return sc;
    };

    const loopHints = parseAnnotations(whileStmt.annots);
    const loopScopeS = loopScope("s");
    const loopBounds = extractBoundsHints(loopHints.invariants, (n) => loopScopeS[n]);
    // Also keep any parameter-level precondition bounds (e.g. `arr.size > 0`)
    const allLoopBounds = [...new Set([...reqBoundsHints, ...loopBounds])];

    const mkStateRelDef = (relName, varsList, extraBounds, sigmaTy) => {
      const sc = { ...paramScope };
      const clauses = [...paramRelClauses("st")];
      varsList.forEach((v, idx) => {
        const expr = sigmaTy === "Unit" ? v.valExpr : mkTupleProj("s", idx, varsList.length);
        sc[v.name] = { expr, ty: v.ty };
        clauses.push(`st.env.get? "${v.name}" = some (${valWrap(expr, v.ty)})`);
      });
      for (const b of extraBounds) clauses.push(b);
      return `abbrev ${relName} ${paramDeclStr} (st : State) (${sigmaTy === "Unit" ? "_" : "s"} : ${sigmaTy}) : Prop :=\n  ${clauses.join(" ∧\n  ")}`;
    };

    // Build pre-loop state relations R_in, R_pre_1, ..., R_loop
    const relDefs = [];
    relDefs.push(mkStateRelDef("R_in", [], reqBoundsHints, "Unit"));

    const preSteps = [];
    let curVars = [];
    for (let idx = 0; idx < preDecls.length; idx++) {
      const d = preDecls[idx];
      const ty = declTypes[d.name];
      const curScope = { ...paramScope };
      for (const v of curVars) curScope[v.name] = { expr: v.valExpr, ty: v.ty };
      const initExpr = renderVelvetExpr(d.init, curScope, ty);
      curVars.push({ name: d.name, ty, valExpr: initExpr });
      const prevRel = idx === 0 ? `R_in ${paramArgStr}` : `R_pre_${idx} ${paramArgStr}`;
      const isLastPre = idx === preDecls.length - 1;
      const nextRel = isLastPre ? `R_loop ${paramArgStr}` : `R_pre_${idx + 1} ${paramArgStr}`;
      if (!isLastPre) {
        relDefs.push(mkStateRelDef(`R_pre_${idx + 1}`, curVars, reqBoundsHints, "Unit"));
      }
      const nextVal = isLastPre
        ? mkTupleExpr(loopVars.map((lv) => curVars.find((v) => v.name === lv.name).valExpr))
        : "()";
      preSteps.push({
        name: `h_pre_${idx + 1}`,
        stmt: emitStmtLean(d),
        prevRel,
        nextRel,
        targetFn: `(fun _ => pure ${nextVal})`,
      });
    }
    relDefs.push(mkStateRelDef("R_loop", loopVars, allLoopBounds, loopSigma));

    // Helper: compile loop-body AST recursively into compositional `tsLoopBodySim` proof terms!
    let stepCounter = 0;
    const bodyProofLines = [];
    const loopRelApp = `(R_loop ${paramArgStr})`;

    function genLoopBodyProof(stmts, inRel, curScopeVars, extraCondExprs, yieldRel = loopRelApp) {
      // Returns { proofVar, targetExpr } where `proofVar : tsLoopBodySim inRel yieldRel R_loop (emitStmtListLean stmts) targetExpr`
      const mkScopeFromS = (sVar) => {
        const sc = { ...paramScope };
        curScopeVars.forEach((v, idx) => {
          sc[v.name] = { expr: mkTupleProj(sVar, idx, curScopeVars.length), ty: v.ty };
        });
        return sc;
      };
      const curSigma = mkTupleType(curScopeVars.map((v) => v.ty));

      // Helper to project back to `loopVars` tuple from `curScopeVars`
      const projectLoopTuple = (sVar, overrides = {}) => {
        const sc = mkScopeFromS(sVar);
        return mkTupleExpr(loopVars.map((lv) => {
          if (overrides[lv.name] !== undefined) return overrides[lv.name];
          return sc[lv.name].expr;
        }));
      };

      if (stmts.length === 0) {
        const pv = `hb_${++stepCounter}`;
        bodyProofLines.push(`  have ${pv} : tsLoopBodySim ${inRel} ${yieldRel} ${loopRelApp} .skip (fun s => pure (.yield s)) := by\n    apply ts_skip_step; ts_leaf`);
        return { proofVar: pv, targetExpr: `(fun s => pure (.yield s))` };
      }

      if (stmts.length === 1) {
        const s = stmts[0];
        if (s.kind === "breakStmt") {
          const pv = `hb_${++stepCounter}`;
          bodyProofLines.push(`  have ${pv} : tsLoopBodySim ${inRel} ${yieldRel} ${loopRelApp} .breakStmt (fun s => pure (.done s)) := by\n    apply ts_break_step; ts_leaf`);
          return { proofVar: pv, targetExpr: `(fun s => pure (.done s))` };
        }
        if (s.kind === "assign") {
          const pv = `hb_${++stepCounter}`;
          const sc = mkScopeFromS("s");
          const targetTy = loopVars.find((v) => v.name === s.name).ty;
          const rhsLean = renderVelvetExpr(s.rhs, sc, targetTy);
          const nextTuple = projectLoopTuple("s", { [s.name]: rhsLean });
          const targetFn = `(fun (s : ${curSigma}) => pure ${nextTuple})`;
          bodyProofLines.push(`  have ${pv}_st : tsStmtSim ${inRel} ${yieldRel} ${emitStmtLean(s)} ${targetFn} := by\n    apply ts_assign <;> ts_leaf`);
          bodyProofLines.push(`  have ${pv} := ts_cont_step (R_d := ${loopRelApp}) (hnj := rfl) ${pv}_st`);
          return { proofVar: pv, targetExpr: `(fun (s : ${curSigma}) => ${targetFn} s >>= fun s' => pure (.yield s'))` };
        }
        if (s.kind === "ite") {
          const sc = mkScopeFromS("s");
          const condLean = renderVelvetExpr(s.cond, sc, "Bool");
          condSplits.push(condLean);
          const thnRel = `(fun st (s : ${curSigma}) => ${inRel} st s ∧ ${condLean})`;
          const elsRel = `(fun st (s : ${curSigma}) => ${inRel} st s ∧ ¬ ${condLean})`;
          const thnRes = genLoopBodyProof(s.thn, thnRel, curScopeVars, [...extraCondExprs, condLean], yieldRel);
          const elsRes = genLoopBodyProof(s.els, elsRel, curScopeVars, [...extraCondExprs, `¬ ${condLean}`], yieldRel);
          const pv = `hb_${++stepCounter}`;
          const tgt = `(fun (s : ${curSigma}) => if ${condLean} then ${thnRes.targetExpr} s else ${elsRes.targetExpr} s)`;
          bodyProofLines.push(`  have ${pv} : tsLoopBodySim ${inRel} ${yieldRel} ${loopRelApp} ${emitStmtLean(s)} ${tgt} := by\n    apply ts_ite_step (c_tgt := fun (s : ${curSigma}) => ${condLean})\n    · ts_leaf\n    · exact ${thnRes.proofVar}\n    · exact ${elsRes.proofVar}`);
          return { proofVar: pv, targetExpr: tgt };
        }
        throw new Error(`Unsupported single loop-body stmt: ${s.kind}`);
      }

      // Sequence `s0; rest...`
      const [s0, ...rest] = stmts;
      if (s0.kind === "letDecl") {
        // Extend scope with local immutable `let` (e.g. `const mid = Math.floor((lo + hi) / 2)`)
        const sc = mkScopeFromS("s");
        const ty = fnHints.natVars.has(s0.name) ? "Nat" : "Int";
        const initLean = renderVelvetExpr(s0.init, sc, ty);
        const nextVars = [...curScopeVars, { name: s0.name, ty }];
        const nextSigma = mkTupleType(nextVars.map((v) => v.ty));
        const nextRelName = `R_mid_${++stepCounter}`;
        const nextTuple = mkTupleExpr([...curScopeVars.map((_, i) => mkTupleProj("s", i, curScopeVars.length)), initLean]);
        const nextSc = {};
        for (const p of paramSpecs) nextSc[p.name] = { expr: p.name, ty: p.ty };
        nextVars.forEach((v, idx) => { nextSc[v.name] = { expr: mkTupleProj("s", idx, nextVars.length), ty: v.ty }; });
        // Propagate `inRel` on the prefix + new binding + equality with `initLean`!
        const prefixTuple = mkTupleExpr(curScopeVars.map((_, i) => mkTupleProj("s", i, nextVars.length)));
        const newProj = mkTupleProj("s", nextVars.length - 1, nextVars.length);
        const initInNext = renderVelvetExpr(s0.init, nextSc, ty);
        bodyProofLines.push(`  let ${nextRelName} (st : State) (s : ${nextSigma}) : Prop :=\n    (∃ st₀, ${inRel} st₀ ${prefixTuple}) ∧\n    ${paramRelClauses("st").join(" ∧ ")} ∧\n    ${nextVars.map((v, idx) => `st.env.get? "${v.name}" = some (${valWrap(mkTupleProj("s", idx, nextVars.length), v.ty)})`).join(" ∧ ")} ∧\n    ${newProj} = ${initInNext}`);
        const pv1 = `hb_${++stepCounter}`;
        const p1 = `(fun (s : ${curSigma}) => pure ${nextTuple})`;
        bodyProofLines.push(`  have ${pv1} : tsStmtSim ${inRel} ${nextRelName} ${emitStmtLean(s0)} ${p1} := by\n    apply ts_letDecl\n    rintro st s hrel\n    refine ⟨${valWrap(initLean, ty)}, ?_, ?_⟩\n    · repeat (first | cases ‹_ ∧ _› | cases ‹_ × _›); try dsimp only at *; ts_eval\n    · refine ⟨⟨st, hrel⟩, ?_⟩; repeat (first | cases ‹_ ∧ _› | cases ‹_ × _›); try dsimp only at *; ts_rel`);
        const restRes = genLoopBodyProof(rest, nextRelName, nextVars, extraCondExprs, yieldRel);
        const pv = `hb_${++stepCounter}`;
        bodyProofLines.push(`  have ${pv} := ts_seq_step (hnj := rfl) ${pv1} ${restRes.proofVar}`);
        return { proofVar: pv, targetExpr: `(fun (s : ${curSigma}) => ${p1} s >>= ${restRes.targetExpr})` };
      }

      if (s0.kind === "assign" && rest.length === 1 && rest[0].kind === "breakStmt") {
        // Common idiom: `result = mid; break;`
        const pv1 = `hb_${++stepCounter}`;
        const sc = mkScopeFromS("s");
        const targetTy = loopVars.find((v) => v.name === s0.name).ty;
        const rhsLean = renderVelvetExpr(s0.rhs, sc, targetTy);
        const nextTuple = projectLoopTuple("s", { [s0.name]: rhsLean });
        const p1 = `(fun (s : ${curSigma}) => pure ${nextTuple})`;
        bodyProofLines.push(`  have ${pv1} : tsStmtSim ${inRel} ${loopRelApp} ${emitStmtLean(s0)} ${p1} := by\n    apply ts_assign <;> ts_leaf`);
        const pv2 = `hb_${++stepCounter}`;
        bodyProofLines.push(`  have ${pv2} : tsLoopBodySim ${loopRelApp} ${yieldRel} ${loopRelApp} .breakStmt (fun s => pure (.done s)) := by\n    apply ts_break_step; ts_leaf`);
        const pv = `hb_${++stepCounter}`;
        bodyProofLines.push(`  have ${pv} := ts_seq_step (hnj := rfl) ${pv1} ${pv2}`);
        return { proofVar: pv, targetExpr: `(fun (s : ${curSigma}) => ${p1} s >>= fun s' => pure (.done s'))` };
      }

      if (s0.kind === "assign") {
        // General assignment sequence inside loop body (e.g. `sum = sum + arr[i]; i = i + 1;`)
        const pv1 = `hb_${++stepCounter}`;
        const sc = mkScopeFromS("s");
        const targetTy = loopVars.find((v) => v.name === s0.name).ty;
        const rhsLean = renderVelvetExpr(s0.rhs, sc, targetTy);
        const nextTuple = projectLoopTuple("s", { [s0.name]: rhsLean });
        const p1 = `(fun (s : ${curSigma}) => pure ${nextTuple})`;
        bodyProofLines.push(`  have ${pv1} : tsStmtSim ${inRel} ${inRel} ${emitStmtLean(s0)} ${p1} := by\n    apply ts_assign <;> ts_leaf`);
        const restRes = genLoopBodyProof(rest, inRel, curScopeVars, extraCondExprs, yieldRel);
        const pv = `hb_${++stepCounter}`;
        bodyProofLines.push(`  have ${pv} := ts_seq_step (hnj := rfl) ${pv1} ${restRes.proofVar}`);
        return { proofVar: pv, targetExpr: `(fun (s : ${curSigma}) => ${p1} s >>= ${restRes.targetExpr})` };
      }

      if (s0.kind === "ite" && hasBreak([s0])) {
        // Possibly-breaking `if` followed by `rest` (e.g. `if (...) { ... break; }; i = i + 1;`)
        const sc = mkScopeFromS("s");
        const condLean = renderVelvetExpr(s0.cond, sc, "Bool");
        condSplits.push(condLean);
        const thnRel = `(fun st (s : ${curSigma}) => ${inRel} st s ∧ ${condLean})`;
        const elsRel = `(fun st (s : ${curSigma}) => ${inRel} st s ∧ ¬ ${condLean})`;
        const thnRes = genLoopBodyProof(s0.thn, thnRel, curScopeVars, [...extraCondExprs, condLean], inRel);
        const pv1 = `hb_${++stepCounter}`;
        bodyProofLines.push(`  have ${pv1}_els : tsLoopBodySim ${elsRel} ${inRel} ${loopRelApp} ${emitStmtListLean(s0.els)} (fun s => pure (.yield s)) := by\n    apply ts_skip_step; ts_leaf`);
        bodyProofLines.push(`  have ${pv1} : tsLoopBodySim ${inRel} ${inRel} ${loopRelApp} ${emitStmtLean(s0)} (fun (s : ${curSigma}) => if ${condLean} then ${thnRes.targetExpr} s else pure (.yield s)) := by\n    apply ts_ite_step (c_tgt := fun (s : ${curSigma}) => ${condLean})\n    · ts_leaf\n    · exact ${thnRes.proofVar}\n    · exact ${pv1}_els`);
        const restRes = genLoopBodyProof(rest, inRel, curScopeVars, extraCondExprs, yieldRel);
        const pv = `hb_${++stepCounter}`;
        bodyProofLines.push(`  have ${pv} := ts_seq_step_brk ${pv1} ${restRes.proofVar}`);
        return {
          proofVar: pv,
          targetExpr: `(fun (s : ${curSigma}) => (if ${condLean} then ${thnRes.targetExpr} s else pure (.yield s)) >>= fun r => match r with | .done s' => pure (.done s') | .yield s' => ${restRes.targetExpr} s')`,
        };
      }

      if (s0.kind === "ite" && !hasBreak([s0])) {
        // Non-breaking `if` followed by `rest` (e.g. `maxElement`: `if (arr[i] > max) { max = arr[i]; }; i = i + 1;`)
        const sc = mkScopeFromS("s");
        const condLean = renderVelvetExpr(s0.cond, sc, "Bool");
        condSplits.push(condLean);
        if (s0.thn.length !== 1 || s0.thn[0].kind !== "assign" || s0.els.length !== 0) {
          throw new Error(`Unsupported non-breaking if in loop: ${exampleName}`);
        }
        const a = s0.thn[0];
        const targetTy = loopVars.find((v) => v.name === a.name).ty;
        const rhsLean = renderVelvetExpr(a.rhs, sc, targetTy);
        const nextTuple = projectLoopTuple("s", { [a.name]: rhsLean });
        const pv1 = `hb_${++stepCounter}`;
        const p1 = `(fun (s : ${curSigma}) => if ${condLean} then pure ${nextTuple} else pure s)`;
        bodyProofLines.push(`  have ${pv1} : tsStmtSim ${inRel} ${inRel} ${emitStmtLean(s0)} ${p1} := by\n    apply ts_ite_cont (c_tgt := fun (s : ${curSigma}) => ${condLean})\n    · ts_leaf\n    · apply ts_assign <;> ts_leaf\n    · apply Sim.cons ts_skip (fun _ _ h => h.1) (fun _ _ h => h) (fun _ h => h) (fun _ _ _ _ h _ => h)`);
        const restRes = genLoopBodyProof(rest, inRel, curScopeVars, extraCondExprs, yieldRel);
        const pv = `hb_${++stepCounter}`;
        bodyProofLines.push(`  have ${pv} := ts_seq_step (hnj := rfl) ${pv1} ${restRes.proofVar}`);
        return { proofVar: pv, targetExpr: `(fun (s : ${curSigma}) => ${p1} s >>= ${restRes.targetExpr})` };
      }

      throw new Error(`Unsupported loop-body sequence head ${s0.kind} in ${exampleName}`);
    }

    const whileCondLean = renderVelvetExpr(whileStmt.cond, loopScopeS, "Bool");
    const bodyInRel = `(fun st (s : ${loopSigma}) => R_loop ${paramArgStr} st s ∧ ${whileCondLean})`;
    const bodyRes = genLoopBodyProof(whileStmt.body, bodyInRel, loopVars, [whileCondLean]);

    const retExprLean = renderVelvetExpr(retStmt.expr, loopScopeS, retLeanTy);

    // Build `congr_target` proof comparing our composed `whileLoopTotal` body with Velvet's!
    const uniqueCondSplits = [...new Set(condSplits)];
    const splitTactics = uniqueCondSplits.map((c, idx) => `by_cases hc${idx} : ${c} <;> simp [hc${idx}]`).join("\n    ");

    proofSection = `${relDefs.join("\n\n")}

/-- Auto-generated forward-simulation certificate for \`${fn.name}\`. -/
theorem ${fn.name}_sim ${paramDeclStr} :
    tsFuncSim (R_in ${paramArgStr}) (fun vh r => vh.1 = ${valWrap("r", retLeanTy)})
      ${fn.name}AST (fun _ => ${fn.name} ${paramArgStr}) := by
${preSteps.map((st) => `  have ${st.name} : tsStmtSim (${st.prevRel}) (${st.nextRel}) ${st.stmt} ${st.targetFn} := by\n    apply ts_letDecl; ts_leaf`).join("\n")}
${bodyProofLines.join("\n")}
  have h_while := ts_whileLoopTotal_cond
    (R_inv := ${loopRelApp}) (R_done := ${loopRelApp})
    (c := ${emitExprLean(whileStmt.cond)})
    (c_tgt := fun (s : ${loopSigma}) => ${whileCondLean})
    (inv_v := fun _ => True) (done_v := fun _ => True) (meas_v := fun _ => ⟨\`m, none, 0⟩)
    (by ts_leaf)
    ${bodyRes.proofVar}
    (by ts_leaf)
  have h_ret : tsFuncSim ${loopRelApp} (fun vh r => vh.1 = ${valWrap("r", retLeanTy)})
      ${emitStmtLean(retStmt)} (fun (s : ${loopSigma}) => pure ${retExprLean}) := by
    apply ts_ret; ts_leaf
  have h_chain := ts_seq_func (hnj := rfl) h_while h_ret
${[...preSteps].reverse().map((st) => `  have h_chain := ts_seq_func (hnj := rfl) ${st.name} h_chain`).join("\n")}
  refine Sim.congr_target ?_ h_chain
  intro _
  unfold ${fn.name} Loop.Gadget.whileLoopTotal
  simp only [bind, Option.bind, pure]
  apply congrArg (fun f => Option.bind (forIn Lean.Loop.mk _ f) _)
  funext _ s
  by_cases hcond : ${whileCondLean} <;> simp [hcond] <;> grind`;
  } else {
    // ── Loop-free imperative function (`clamp`) ──
    const decls = fn.stmts.filter((s) => s.kind === "letDecl");
    const retStmt = fn.stmts[fn.stmts.length - 1];
    const midStmts = fn.stmts.slice(0, -1);
    const localVars = decls.map((d) => ({ name: d.name, ty: fnHints.natVars.has(d.name) ? "Nat" : "Int" }));
    const midSigma = mkTupleType(localVars.map((v) => v.ty));
    const midScope = (sVar) => {
      const sc = { ...paramScope };
      localVars.forEach((v, idx) => { sc[v.name] = { expr: mkTupleProj(sVar, idx, localVars.length), ty: v.ty }; });
      return sc;
    };
    const rInDef = `abbrev R_in ${paramDeclStr} (st : State) (_ : Unit) : Prop :=\n  ${[...paramRelClauses("st"), ...reqBoundsHints].join(" ∧\n  ")}`;
    const rMidDef = `abbrev R_mid ${paramDeclStr} (st : State) (s : ${midSigma}) : Prop :=\n  ${[...paramRelClauses("st"), ...localVars.map((v, idx) => `st.env.get? "${v.name}" = some (${valWrap(mkTupleProj("s", idx, localVars.length), v.ty)})`), ...reqBoundsHints].join(" ∧\n  ")}`;

    const stepLines = [];
    const stepVars = [];
    midStmts.forEach((s, idx) => {
      const sv = `hs_${idx + 1}`;
      stepVars.push(sv);
      if (s.kind === "letDecl") {
        const initLean = renderVelvetExpr(s.init, paramScope, localVars[0].ty);
        stepLines.push(`  have ${sv} : tsStmtSim (R_in ${paramArgStr}) (R_mid ${paramArgStr}) ${emitStmtLean(s)} (fun _ => pure ${initLean}) := by\n    apply ts_letDecl; ts_leaf`);
      } else if (s.kind === "ite") {
        const sc = midScope("s");
        const condLean = renderVelvetExpr(s.cond, sc, "Bool");
        const a = s.thn[0];
        const rhsLean = renderVelvetExpr(a.rhs, sc, localVars[0].ty);
        stepLines.push(`  have ${sv} : tsStmtSim (R_mid ${paramArgStr}) (R_mid ${paramArgStr}) ${emitStmtLean(s)} (fun (s : ${midSigma}) => if ${condLean} then pure ${rhsLean} else pure s) := by\n    apply ts_ite_cont (c_tgt := fun (s : ${midSigma}) => ${condLean})\n    · ts_leaf\n    · apply ts_assign <;> ts_leaf\n    · apply Sim.cons ts_skip (fun _ _ h => h.1) (fun _ _ h => h) (fun _ h => h) (fun _ _ _ _ h _ => h)`);
      } else {
        throw new Error(`Unsupported stmt in loop-free fn: ${s.kind}`);
      }
    });
    const retExprLean = renderVelvetExpr(retStmt.expr, midScope("s"), retLeanTy);
    proofSection = `${rInDef}

${rMidDef}

/-- Auto-generated forward-simulation certificate for \`${fn.name}\`. -/
theorem ${fn.name}_sim ${paramDeclStr} :
    tsFuncSim (R_in ${paramArgStr}) (fun vh r => vh.1 = ${valWrap("r", retLeanTy)})
      ${fn.name}AST (fun _ => ${fn.name} ${paramArgStr}) := by
${stepLines.join("\n")}
  have h_ret : tsFuncSim (R_mid ${paramArgStr}) (fun vh r => vh.1 = ${valWrap("r", retLeanTy)})
      ${emitStmtLean(retStmt)} (fun (s : ${midSigma}) => pure ${retExprLean}) := by
    apply ts_ret; ts_leaf
  have h_chain := h_ret
${[...stepVars].reverse().map((sv) => `  have h_chain := ts_seq_func (hnj := rfl) ${sv} h_chain`).join("\n")}
  refine Sim.congr_target ?_ h_chain
  intro _
  simp only [${fn.name}, bind, Option.bind, pure]
  grind`;
  }

  // Build final soundness theorem statement & proof!
  const initEnvLean = `[${paramSpecs.map((p) => `("${p.name}", ${valWrap(p.name, p.ty, p.arrLoc)})`).join(", ")}]`;
  const heapArrs = paramSpecs.filter((p) => p.ty === "Array Int").map((p) => p.name);
  const initStateLean = `{ env := ${initEnvLean}, heap := #[${heapArrs.join(", ")}] }`;
  const reqParams = reqMatches.map((r, i) => `(hreq_${i + 1} : ${r})`).join(" ");
  const ensProps = ensMatches.map((e) => `(${e})`).join(" ∧\n        ");
  const meetUnpackLines = [];
  if (ensMatches.length === 1) {
    meetUnpackLines.push(`  have he1 := hpost`);
    meetUnpackLines.push(`  simp [Named.mk_eq] at he1`);
    meetUnpackLines.push(`  exact ⟨res, hveq, he1⟩`);
  } else {
    let cur = "hpost";
    const names = [];
    for (let i = 0; i < ensMatches.length - 1; i++) {
      const n = `he${i + 1}`;
      const rest = i === ensMatches.length - 2 ? `he${i + 2}` : `hrest${i + 1}`;
      meetUnpackLines.push(`  have ⟨${n}, ${rest}⟩ := prop_meet_elim ${cur}`);
      names.push(n);
      if (i === ensMatches.length - 2) names.push(rest);
      cur = rest;
    }
    meetUnpackLines.push(`  simp [Named.mk_eq] at ${names.join(" ")}`);
    meetUnpackLines.push(`  exact ⟨res, hveq, ${names.join(", ")}⟩`);
  }

  const preProof = reqMatches.length === 0
    ? `by trivial`
    : reqMatches.length === 1
      ? `by simp [Named.mk_eq]; exact hreq_1`
      : `by simp [Named.mk_eq]; exact ⟨${reqMatches.map((_, i) => `hreq_${i + 1}`).join(", ")}⟩`;

  const relInProof = reqBoundsHints.length === 0
    ? `by simp [R_in, Env.get?]`
    : `by simp [R_in, Env.get?]; omega`;

  const content = `/-
  AUTO-GENERATED by lemmascript-validate/tools/gen-valid.mjs
  Source: ../LemmaScript/examples/${exampleName}.ts
  Target: ../LemmaScript/examples/${exampleName}.def.lean + .proof.lean
-/
import Velvet
import LemmaScriptValidate

namespace Generated.${capName}

open LemmaScriptValidate
open LemmaScriptValidate.TS

/-! ## 1. Verbatim Velvet definitions & proof from LemmaScript -/

${stripImports(typesSrc)}

${cleanSpec}

${stripImports(defSrc)}

${stripImports(proofSrc)}

/-! ## 2. Deep-embedded TSCore AST (parsed directly from ${exampleName}.ts) -/

def ${fn.name}AST : Stmt :=
  ${astLean}

/-! ## 3. Auto-generated Translation Validation Certificate -/

${proofSection}

/-! ## 4. End-to-End Soundness Theorem on TSCore -/

theorem ${fn.name}_ts_sound ${paramDeclStr} ${reqParams} :
    ¬ FuncFail ${fn.name}AST ${initStateLean} ∧
    ∀ vh, FuncRet ${fn.name}AST ${initStateLean} vh →
      ∃ res : ${retLeanTy}, vh.1 = ${valWrap("res", retLeanTy)} ∧
        ${ensProps} := by
  have hvelvet := ${fn.name}.spec ${paramArgStr}
  have hsound := Sim.sound_of_triple
    (s₀ := ())
    (t₀ := ${initStateLean})
    hvelvet
    (fun h => by simp [Named.mk_eq] at h)
    (${fn.name}_sim ${paramArgStr})
    (${preProof})
    (${relInProof})
  refine ⟨hsound.1, ?_⟩
  intro vh hret
  rcases hsound.2 vh hret with ⟨res, hpost, hveq⟩
${meetUnpackLines.join("\n")}

end Generated.${capName}
`;

  return { capName, fnName: fn.name, content };
}

// ── Main ────────────────────────────────────────────────────────────────────

const examples = process.argv.slice(2);
const targets = examples.length > 0
  ? examples
  : ["clamp", "arraySum", "linearSearch", "maxElement", "isSorted", "binarySearch"];

mkdirSync(outDir, { recursive: true });
const imports = [];

for (const ex of targets) {
  const { capName, content } = buildValidLean(ex);
  const outPath = path.join(outDir, `${capName}Valid.lean`);
  writeFileSync(outPath, content, "utf8");
  imports.push(`import Generated.${capName}Valid`);
  console.log(`Generated ${path.relative(rootDir, outPath)}`);
}

// Also keep any additional validation modules present in Generated/
for (const extra of ["ArrayContainsValid", "CountOddsValid", "CountKeepValid", "SwitchEmptyArmValid", "FloorDivValid", "SwitchGuardedBreakValid", "NullishValid", "OptionReassignValid", "SwapValid"]) {
  if (existsSync(path.join(outDir, `${extra}.lean`)) && !imports.includes(`import Generated.${extra}`)) {
    imports.push(`import Generated.${extra}`);
  }
}

writeFileSync(path.join(rootDir, "Generated.lean"), imports.join("\n") + "\n", "utf8");
console.log(`Updated Generated.lean (${imports.length} modules)`);

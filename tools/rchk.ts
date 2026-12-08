// proof/tools/rchk.ts FILE... [--verdict | --run]: (--run runs the program and prints its output)
// checks proof files of bend2-libs/deflate on the cluster,
// one file per mini, in parallel. Ships the bend2 checker of $J/bend-main,
// the deflate directory and the gralha-byte-words package (as a HOME with
// .bend/lib). Prints per file: ALL PROOFS CHECK / OK modulo unused foreign
// effects / the first lines of the failure.
import * as child from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import * as lib from "/Users/macolas/Software/bend2-core/gates/_lib.ts";

const J = process.env.TMPDIR_RCHK ?? "/tmp";
const DEFL = process.env.DEFL ?? path.join(import.meta.dirname, "..", "..");
const LIB = "/Users/macolas/.bend/lib";
const MARK = "@@rchk";
// CACHE=1: check through bend-cache (BEND2 must be a stock bend2 whose
// ../tools/bend-cache patches it); the local trace store at RCHK_CACHE
// ships with each job and the traces each node makes merge back into it
const CACHE = process.env.CACHE === "1";
const STORE = process.env.RCHK_CACHE ?? path.join(process.env.HOME ?? "/tmp", ".cache", "bend-rchk", "traces.json");
const BEND2 = process.env.BEND2 ?? "/Users/macolas/.claude-profiles/pool/jobs/54632bf2/tmp/bend-main/bend2";

function pack(): Buffer {
  const tmp = fs.mkdtempSync(path.join(J, "rpack-"));
  if (CACHE) {
    fs.cpSync(path.join(BEND2, "..", "tools", "bend-cache", "src"), path.join(tmp, "bend-cache"), { recursive: true });
    if (fs.existsSync(STORE)) fs.copyFileSync(STORE, path.join(tmp, "traces.json"));
  }
  fs.cpSync(BEND2, path.join(tmp, "bend2"), {
    recursive: true, filter: (p) => fs.statSync(p).isDirectory()
      ? !/\/(docs|pack|tests)$/.test(p) : /\.(ts|bend|c|js|json)$/.test(p) });
  fs.cpSync(DEFL, path.join(tmp, "deflate"), { recursive: true,
    filter: (p) => !/\/(bench|\.git)$/.test(p) });
  fs.cpSync(path.join(DEFL, "..", "gzip-frame"), path.join(tmp, "gzip-frame"), { recursive: true, filter: (p) => !/\/(\.git|tests)$/.test(p) });
  fs.cpSync(path.join(DEFL, "..", "byte-words"), path.join(tmp, "byte-words"), { recursive: true, filter: (p) => !/\/(\.git|tests)$/.test(p) });
  fs.cpSync(path.join(DEFL, "..", "ustar"), path.join(tmp, "ustar"), { recursive: true, filter: (p) => !/\/(\.git|tests)$/.test(p) });
  fs.cpSync(path.join(DEFL, "..", "crc32"), path.join(tmp, "crc32"), { recursive: true, filter: (p) => !/\/(\.git|tests)$/.test(p) });
  fs.cpSync(path.join(DEFL, "..", "tar"), path.join(tmp, "tar"), { recursive: true, filter: (p) => !/\/\.git$/.test(p) });
  const names = path.join(tmp, "home", ".bend", "lib", "names");
  fs.mkdirSync(names, { recursive: true });
  for (const n of fs.readdirSync(path.join(LIB, "names"))) {
    if (!n.startsWith("gralha-byte-words")) continue;
    const h = fs.readFileSync(path.join(LIB, "names", n), "utf8").trim();
    fs.copyFileSync(path.join(LIB, "names", n), path.join(names, n));
    fs.cpSync(path.join(LIB, h), path.join(tmp, "home", ".bend", "lib", h), { recursive: true });
  }
  const tar = child.spawnSync("tar", ["-czf", "-", "-C", tmp, "."], { maxBuffer: 1 << 28 });
  fs.rmSync(tmp, { recursive: true, force: true });
  return tar.stdout;
}

function verdict(out: string): string {
  if (process.env.RAW) return out;
  if (out.includes("ALL PROOFS CHECK")) return "ALL PROOFS CHECK";
  const errs = out.split("\n").filter((l) => l.startsWith("Error")).length;
  if (out.includes("no law or proof uses these defs") && errs === 1) return "OK modulo unused foreign effects";
  const lines = out.split("\n").filter((l) => !/^\s+at /.test(l));
  return lines.slice(0, Number(process.env.LINES_OUT ?? 30)).map((l) => l.slice(0, 400)).join("\n");
}

// a node's store, merged trace by trace into the local one (same checker)
function merge(b64: string): void {
  const got = JSON.parse(child.execSync("base64 -d | gzip -dc", { input: b64, maxBuffer: 1 << 30 }).toString());
  let mine = { ver: got.ver, traces: {} as Record<string, unknown> };
  try { const s = JSON.parse(fs.readFileSync(STORE, "utf8")); if (s.ver === got.ver) mine = s; } catch {}
  Object.assign(mine.traces, got.traces);
  fs.mkdirSync(path.dirname(STORE), { recursive: true });
  fs.writeFileSync(STORE + ".tmp", JSON.stringify(mine));
  fs.renameSync(STORE + ".tmp", STORE);
}

const files = process.argv.slice(2).filter((a) => !a.startsWith("--"));
const RUN = process.argv.includes("--run");
const extra = process.argv.includes("--verdict") ? "--verdict" : RUN ? "" : "--check-only";
const tarball = pack();
const nodes = await lib.node_lock();
const results: Record<string, string> = {};
const jobs: lib.Job[] = files.map((f) => async (node: number) => {
  const tag = f.replace(/[^A-Za-z0-9]/g, "_");
  const script = `d=$HOME/bend-proof/${tag}-$$; rm -rf $d; mkdir -p $d; cd $d; tar -xzf -;`
    + ` echo "${MARK} up"; BEND_TRUST_IMPORTS=${process.env.TRUST === "1" ? "1" : "0"} BEND_DEF_TIMES=${process.env.TIMES === "1" ? "1" : "0"} BEND_LAZY=${process.env.LAZY === "1" ? "1" : "0"} BEND_NATIVE=${process.env.NATIVE === "1" ? "1" : "0"} ${process.env.RCHK_ENV ?? ""} HOME=$d/home BUN_JSC_forceRAMSize=6000000000 BUN_JSC_maxPerThreadStackUsage=16777216`
    + ` perl -e 'alarm shift; exec @ARGV' ${Number(process.env.RCHK_TIMEOUT ?? 3200)} ${lib.BUN} ${CACHE && extra === "--check-only" ? "bend-cache/cache.ts --bend bend2 --cache $d/traces.json --stats" : "bend2/main.ts"} deflate/${f} ${CACHE && extra === "--check-only" ? "" : extra} > out.txt 2>&1; echo "${MARK} exit $?";`
    + (CACHE ? ` [ -f traces.json ] && echo "${MARK} cache $(gzip -c traces.json | base64 | tr -d '\\n')"; grep "^bend-cache:" out.txt | sed "s/^/  @@/";` : "")
    + (process.env.TIMES === "1" ? ` grep "^@@t*time" out.txt | sort -k2 -rn | head -${process.env.TOP ?? 15} | sed "s/^@@/  @@/"; grep -v "^@@t*time" out.txt > o2.txt; mv o2.txt out.txt;` : "")
    + (process.env.CTX === "1" ? (process.env.TAIL === "1" ? ` tail -c 6000 out.txt;` : ` head -c 30000 out.txt;`) + ` cd /; rm -rf $d` : ` grep -v "^- [A-Za-z0-9_.]* *: " out.txt | head -c 30000; cd /; rm -rf $d`);
  const t0 = Date.now();
  const got = await lib.ssh(node, script, tarball, Number(process.env.RCHK_TIMEOUT ?? 3200) * 1000);
  if (!got.out.includes(MARK + " up")) throw new Error("node", { cause: got.err });
  for (const l of got.out.split("\n")) if (l.startsWith(MARK + " cache ")) merge(l.slice(MARK.length + 7));
  const lines_ = got.out.split("\n").filter((l) => !l.startsWith(MARK));
  const times = lines_.filter((l) => l.startsWith("  @@")).map((l) => l.slice(4)).join("\n");
  const out = lines_.filter((l) => !l.startsWith("  @@")).join("\n");
  results[f] = (RUN ? "\n" + out.trim() : verdict(out)) + `  [${((Date.now() - t0) / 1000).toFixed(0)}s, ${lib.node_name(node)}]`;
  console.log("== " + f + ": " + results[f] + (times ? "\n" + times : ""));
});
await lib.node_pool(nodes, jobs);
lib.node_free();
process.exit(0);

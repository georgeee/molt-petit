import Spec
import Molt
import MoltPetit
import Rust
import Paper.Proofs

/-!
Run by `tools/paper-check.sh`, which writes the paper's `\code{}` tokens to
`.lake/paper-check/cited.txt`. Fails unless
* every cited name that is a theorem of the development is `MoltPaper.xxx`
  with statement `MoltPaper.thm_xxx` (in `Spec/Statements.lean`);
* every cited definition is declared in `Spec/`;
* every cited `\code{}` identifier outside `nonLeanAllowlist` resolves in the development;
* every theorem in `Spec/`, `Molt/`, `MoltPetit/`, `Rust/`, `Paper/` depends on no
  axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

open Lean Elab Command

def thmName : Name → Name
  | .str p s => .str p ("thm_" ++ s)
  | n => n

/-- `\code{...}` tokens in `paper/molt.tex` that are structure fields, local
hypothesis/parameter names, or Rust prototype types rather than Lean declarations. -/
def nonLeanAllowlist : List String :=
  [ "FoldVerifier", "ValidatorSigner"
  , "advBad", "bad", "certTime", "chain_order", "contentsHash", "declared"
  , "hChainOrder", "hCover", "hExpDecomp", "hG", "hHonAdm", "hIdInj", "hNet"
  , "hPostHi", "hPostLo", "hPreHi", "hPreLo", "hRecvPostAvail", "hRecvPreAvail"
  , "hSigG", "hT", "hUnforge", "hbridge"
  , "honest_mapped", "honest_once", "id", "id_inj", "inNet", "keyIndex"
  , "notAfter", "offline", "outOfT", "prev", "recommendedSlot", "rented"
  , "tail", "verify" ]

elab "#paper_check" : command => do
  let env ← getEnv
  let modOf (c : Name) : Name :=
    match env.getModuleIdxFor? c with
    | some i => env.header.moduleNames[i.toNat]!
    | none => .anonymous
  let toks := (← IO.FS.readFile ".lake/paper-check/cited.txt").splitOn "\n" |>.filter (· ≠ "")
  for t in toks do
    let b := t.toName
    let ours (c : Name) := [`Spec, `Molt, `MoltPetit, `Rust].any (·.isPrefixOf (modOf c))
    let dev := [`Molt ++ b, `MoltPetit.Model ++ b, b, `Rust ++ b, `MoltPetit ++ b, `molt_petit ++ b].filter
      fun c => env.contains c && ours c
    let isThm := dev.any fun c => (env.find? c).any (·.isTheorem) && !env.isProjectionFn c
    let isPaperThm := (env.find? (`MoltPaper ++ b)).any (·.isTheorem) &&
      modOf (`MoltPaper ++ b) == `Paper.Proofs
    if isThm || isPaperThm then
      unless (env.find? (`MoltPaper ++ b)).any (·.isTheorem) &&
          modOf (`MoltPaper ++ thmName b) == `Spec.Statements do
        logError m!"paper cites theorem `{t}`: needs MoltPaper.{thmName b} in Spec/Statements.lean and MoltPaper.{t} in Paper/Proofs.lean"
    -- `Molt` re-exports some Spec definitions under the same name (abbrevs,
    -- or a copy proved equal by `rfl`); a citation is fine when one of the
    -- candidates is declared in Spec/.
    else if let some c := dev.head? then
      unless dev.any (fun c' => (`Spec).isPrefixOf (modOf c')) do
        logError m!"paper cites `{t}` = {c}, declared in {modOf c}, not in Spec/"
    else if !nonLeanAllowlist.contains t then
      logError m!"paper cites `{t}`, which resolves to no declaration in Spec/Molt/MoltPetit/Rust/Paper"
  let ourMods := [`Spec, `Molt, `MoltPetit, `Rust, `Paper]
  for (n, ci) in env.constants.map₁.toList do
    if ci.isTheorem && ourMods.any (·.isPrefixOf (modOf n)) then
      for a in ← liftCoreM (collectAxioms n) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
          logError m!"{n} depends on axiom {a}"

#paper_check

# End to end (Lean v4.34.1, OpenAI's toolchain)

The same bridge, built on openai/math's pins (Lean v4.34.1, Mathlib `d13f23b`), with OpenAI's trusted challenge
file imported rather than copied. So its conclusion is exactly the hypothesis of OpenAI's comparator-certified
`main_of_weakETH`.

```lean
theorem WeakETHBridge.C2c.siteWeakETH_implies_openAI_WeakETH_unconditional :
    OMA.S_weak_exponential_time_hypothesis.SiteWeakETH → OAI.Computability.MultitapeWeakETH.WeakETH

theorem WeakETHBridge.EndToEnd.siteWeakETH_implies_mainStatement
    (hOAI : WeakETH → MainStatement) : SiteWeakETH → MainStatement
```

Both report only `propext`, `Classical.choice`, `Quot.sound`. `MainStatement` is OpenAI's Ω(n·√log n) lower bound for
multitape integer multiplication (randomized and nondeterministic), which they show essentially tight.
- `hOAI` is OpenAI's `main_of_weakETH`.
- OpenAI's comparator certifies it, with the same three axioms, against `oai/ComparatorChallenges/MultitapeWeakETH.lean`,
  the file imported here unchanged.
- Their roughly 26k-line proof is not rebuilt here, so the composition rests on our Lean proof plus their certificate,
  meeting at one shared declaration.

## Contents
- `WeakETHBridge.lean`: the bridge. It compiled on v4.34.1 unchanged, apart from importing OpenAI's file instead of
  copying it.
- `oai/ComparatorChallenges/MultitapeWeakETH.lean`: openai/math@3344da5, unchanged (Apache-2.0, Copyright OpenAI).
- `vendor/`: 95 modules of anthropics/formal-math@487d559 `eth/proof` (Apache-2.0, Copyright Anthropic, PBC).
  - The license is in `vendor/LICENSE-anthropic-formal-math`.
  - Five files were adapted to Mathlib renames; `vendor/PATCHES.md` lists every change. No statement changed.

## Building
```
cd end-to-end
lake exe cache get
lake build
```

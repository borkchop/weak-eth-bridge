# Weak ETH bridge

A Lean 4 / Mathlib proof, **with no remaining hypotheses**, that the Weak Exponential Time Hypothesis as
stated for [Left to Solve](https://lefttosolve.com) implies OpenAI's `WeakETH` (openai/math, family 379,
`OAI.Computability.MultitapeWeakETH.WeakETH`).
- The site's statement: Mathlib `TM2` machines, inputs as bitstrings, a binary-index 3-CNF encoding.
- OpenAI's statement: deterministic multitape machines, a unary sorted CNF encoding, a variable-count power saving.

## Main theorem

```lean
theorem WeakETHBridge.C2c.siteWeakETH_implies_openAI_WeakETH_unconditional :
    OMA.S_weak_exponential_time_hypothesis.SiteWeakETH →
      OAI.Computability.MultitapeWeakETH.WeakETH
```

`#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry` and no
`native_decide`.

So any result OpenAI proves from `WeakETH` holds, in Lean, under the site's textbook statement of Weak ETH.

## The definitions are exact

- OpenAI's `WeakETH`, `PowerSavingDecision`, `FiniteMultiTapeMachine`, `MultiTapeHaltsIn` and `encodeCNF`
  are copied verbatim from openai/math@3344da5 (`lean/ComparatorChallenges/MultitapeWeakETH.lean`,
  lines 19–175). The only change is an added `end OAI.Computability`.
- The site-side statement is the `main` of the Lean statement drafted for the Left to Solve Weak ETH
  proposal (lefttosolve2/open-math-agents PR #167973).

## How the proof goes

1. **Stage A (asymptotics).** A power-saving multitape decider (time `2^{C v^{1−η}} · poly`), turned into
   a `TM2` decider for the site's language, runs in time `≤ K · 2^{L^{1−η/2}}` at every input length `L`.
   This contradicts the site statement at `ε = η/2`.
2. **Stage B (simulation).** `Sim.tm M` is an explicit Mathlib `FinTM2` that simulates any
   `FiniteMultiTapeMachine` `M`:
   - each tape is kept as two stacks;
   - one `TM2` step simulates one multitape step;
   - the time bound is `(2|K|+4)(t+n+1)` (`Sim.simulate`).
3. **Stage C1 (composition).** `Compose.compose` runs two `FinTM2` machines one after the other, with time
   `m₂ + 2|l'| + 2 + m₁`. Merged Mathlib has no composition lemma yet. Two open Mathlib PRs prove it, with the same
   two-pass transfer and a polynomial-time conclusion: leanprover-community/mathlib4#44441 (vincentqb, building on
   #44440) and #46794 (tempico). The version here states the exact step count instead.
4. **Stage C2a–b (re-encoding).** `ReEnc.reenc` maps a site input to OpenAI's encoding of the formula with
   its variables renamed. Malformed inputs map to a fixed unsatisfiable formula. Proved about it:
   - correctness (`satAnswer = threeSATDec`);
   - width ≤ 3;
   - `v ≤ |x|`;
   - `|reenc x| ≤ (|x|+1)³` for `x ≠ []`.

   Composing per input keeps `v ≤ L` in the time bound (`simulationHypothesis_of_reencoder`).
5. **Stage C2c (the re-encoder in polynomial time).** `polyT_reenc : PolyT ReEnc.reenc`, proved with
   Anthropic's `Groundwork` toolkit (see Credits). The list-based version `renc` is proved equal to
   `reenc`. It consists of:
   - the decoder (`decode3CNF`);
   - a duplicate-free sort by rank (`rankSort`), proved equal to `Finset.sort`;
   - lexicographic comparison of clauses (`lexLt`), proved equal to Lean's list order;
   - OpenAI's framing (`frame`, `encodeList`).

   `CountKSat.exists_tmW` then yields the `TM2` machine (`reencoder_of_polyT`).

## End to end, on OpenAI's toolchain

`end-to-end/` builds the same bridge on Lean v4.34.1 (OpenAI's pins). It imports OpenAI's trusted challenge file
unchanged, so it concludes exactly the hypothesis of their comparator-certified `main_of_weakETH`. It also states
the composition:

```lean
theorem WeakETHBridge.EndToEnd.siteWeakETH_implies_mainStatement
    (hOAI : WeakETH → MainStatement) : SiteWeakETH → MainStatement
```

So the site's Weak ETH implies OpenAI's essentially tight Ω(n·√log n) lower bound for multitape integer
multiplication. This rests on our Lean proof plus OpenAI's certificate for `main_of_weakETH`; see
`end-to-end/README.md`.

## Building

Lean `v4.33.1`. Mathlib `v4.33.1` (commit `0df444a3`) is the pin used by Left to Solve, and also the one
used by anthropics/formal-math.

```
lake exe cache get
lake build
```

The first build compiles the needed part of anthropics/formal-math (about 2,300 modules on top of the
Mathlib cache), which takes a while.

## Credits

- **OpenAI:** the mathematics and Lean definitions of `WeakETH` and the multitape model (openai/math,
  Apache-2.0).
- **Anthropic:** the polynomial-time toolkit for Mathlib's `TM2` (`Groundwork`: `PolyT`, its closure
  lemmas, and `CountKSat.exists_tmW`), from anthropics/formal-math@487d559, `eth/` (Apache-2.0). It is
  used as a Lake dependency, not copied.
- **MIT Hardness Group (arXiv:2611.02650):** the hypothesis's name and its equivalence to the Stearns–Hunt
  Satisfiability Hypothesis.
- **sturdy4days:** an independent replay of Stage A. They also derived the encoded-length identity in the
  review of PR #167973, independently of the version proved here.

This bridge was written with AI assistance (Claude Code), with research support from Grok.

# Weak ETH bridge (Stage A)

A Lean 4 / Mathlib proof that the Weak Exponential Time Hypothesis as stated for
[Left to Solve](https://lefttosolve.com) (Mathlib `TM2` machines, inputs as bitstrings, a
binary-index 3-CNF encoding) implies OpenAI's `WeakETH` (openai/math, family 379,
`OAI.Computability.MultitapeWeakETH.WeakETH`), **assuming one explicitly stated simulation hypothesis**.

## Main theorem

```lean
theorem WeakETHBridge.siteWeakETH_implies_openAI_WeakETH (hsim : SimulationHypothesis) :
    SiteWeakETH → WeakETH
```

`#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound` (no `sorry`, no `native_decide`).

## What is proved, and what is assumed

- **Definitions are exact.** OpenAI's `WeakETH`, `PowerSavingDecision`, `FiniteMultiTapeMachine`,
  `MultiTapeHaltsIn` and `encodeCNF` are copied verbatim from openai/math@3344da5
  (`lean/ComparatorChallenges/MultitapeWeakETH.lean`). The site-side statement is the `main` of the
  Lean statement drafted for the Left to Solve Weak ETH proposal (PR #167973).
- **Assumed (`SimulationHypothesis`):** a deterministic multitape decider for OpenAI-encoded 3-SAT,
  running in time `T v ℓ` (monotone), yields a Mathlib `TM2` decider for the site's 3-SAT language
  running in time `a · (T L (L+1)^3 + L + 1)^e` on inputs of length `L`. This packages three
  standard facts: renaming a formula to its occurring variables (`v ≤ L`), re-encoding it in OpenAI's
  unary, sorted format (length `≤ (L+1)^3`, in polynomial time), and simulating multitape machines on
  stacks with constant overhead per step. None of these is formalized here.
- **Proved:** all of the asymptotics. A power-saving decider (time `2^{C v^{1-η}} · poly`) would give
  a `TM2` decider running in time `≤ K · 2^{L^{1-η/2}}` at **every** input length `L`, contradicting the
  site statement at `ε = η/2`.

Consequently, results that OpenAI proves from `WeakETH` (for example the `Ω(n √log n)` lower bound for
multitape integer multiplication) hold under the site's statement plus `SimulationHypothesis`.

## Roadmap

- Stage B: prove the multitape-to-`TM2` simulation.
- Stage C: prove the polynomial-time re-encoding into OpenAI's format.

## Building

Lean `v4.33.1`, Mathlib `v4.33.1` (the pin used by Left to Solve).

```
lake exe cache get
lake build
```

## Credits

The mathematics and Lean definitions of `WeakETH` and the multitape model are OpenAI's (Apache-2.0).
The hypothesis's name and its equivalence to the Stearns–Hunt Satisfiability Hypothesis are due to
the MIT Hardness Group (arXiv:2611.02650). This bridge was written with AI assistance
(Claude Code), with research support from Grok.

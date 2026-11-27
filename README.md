# Hardy's Ω theorems in Lean 4: the Dirichlet divisor problem and the Gauss circle problem

Author: Sky ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone package, 2026-11-26; v0.2.0 adds the circle problem, 2026-11-27.

> **AI disclosure.** The Lean proofs and this package were written with AI assistance (Claude, by Anthropic), under
> the author's direction. The result is listed only because the Lean kernel checks it here and `#print axioms`
> shows nothing beyond Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## The theorem

With D(x) = Σ_{n ≤ x} d(n) and Δ(x) = D(x) − x log x − (2γ − 1) x: Dirichlet (1849) showed Δ(x) = O(√x), and
Hardy (1916) showed Δ(x) is not o(x^{1/4}).

```lean
theorem DirichletDivisorProblem.divisor_error_dirichlet :
    divisorError =O[atTop] fun x => Real.sqrt x

open Filter Asymptotics Real

theorem DirichletDivisorProblem.divisor_error_hardy :
    ¬ (divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 4))
```

The definitions `divisorSummatory`, `divisorError` and both statements are, token for token, those of
google-deepmind/formal-conjectures (`FormalConjectures/Wikipedia/DirichletDivisorProblem.lean`, commit `ea8e3e19`,
where the proof is `sorry`), under the same namespace and `open` line. formal-conjectures is on another Lean toolchain,
so they are copied (Apache-2.0, see `NOTICE`) and checked by `controls/hardy_omega_fc_fidelity.py`. No hypothesis.

Dirichlet's bound comes from the hyperbola method (`LeanClassics.DivisorProblem`). Hardy's proof route (no Voronoi series): if Δ = o(x^{1/4}), then G(s) = ∫₁^∞ Δ(x) x^{−s−1} dx = ζ(s)²/s − 1/(s−1)² −
(2γ−1)/(s−1) continues to Re s > 1/4, and Plancherel gives ε ∫ |G(1/4+ε+it)|² dt → 0 (`HardyOmegaFC/Mellin`,
`Continuation`, `Plancherel`). On the other side, the functional equation with an explicit vertical Stirling bound
(`Chi`, `Vendor/HeatFlowStirling`) and a lower bound for the fourth moment of ζ (`FourthMoment`) give
ε ∫ |ζ(1/4+ε+it)²/s|² dt ≥ c > 0 (`Glue`), a contradiction.

The mathematics is Dirichlet's and Hardy's; the formal proof is ours.

## The circle problem (v0.2.0)

With N(r) the number of integer points of ℤ² in the closed disc of radius r and E(r) = N(r) − πr², Hardy and
Landau (1915) showed E(r) is not o(r^{1/2}(log r)^{1/4}).

```lean
open Filter
open scoped EuclideanGeometry Real Topology

theorem GaussCircleProblem.error_not_isLittleO : ¬E =o[atTop] (fun r => √r * √√r.log)
```

The definitions and the statement are, token for token, those of formal-conjectures
(`FormalConjectures/Wikipedia/GaussCircleProblem.lean`, commit `ea8e3e19`, proof `sorry`), under the same namespace and
`open` lines (`HardyOmegaFC/Circle.lean`, `HardyOmegaFC/CircleHardy.lean`). No hypothesis. Route (Hardy's): the Gaussian average ∫ φ_δ(u) E(R+u) du is expanded by Poisson summation over ℤ² (`CircleLattice`,
`CirclePoisson`), with the disc's Fourier transform and its J₁ asymptotic (`DiscFourier`, `DiscAsymp`), into a smoothed
Voronoi series with an explicit error (`CircleVoronoi`). If E were o(√r (log r)^{1/4}), Dirichlet's simultaneous
approximation picks R where the first terms of that series all have cosine ≤ −1/2, so the average is too negative,
a contradiction (`CircleReduction`).

## Other Lean work we know of (searched 2026-11-26)

| where | what it has |
|---|---|
| google-deepmind/formal-conjectures `DirichletDivisorProblem.lean` | both statements, proof `sorry`, no `formal_proof` link |
| formal-conjectures PRs #2612, #3136 (closed) | submissions that still contain `sorryAx`; not proofs |
| formal-conjectures `GaussCircleProblem.lean` | `error_not_isLittleO`, proof `sorry` (checked 2026-11-27) |
| formal-conjectures pull request 7660 (open) | links proofs of `error_le` and `exact_form_floor`, not `error_not_isLittleO` |
| this package | formal-conjectures' exact statements, proved |

Searched by GitHub code search (default branches only) and formal-conjectures' PR list. "None found" is a search
result with those limits, not proof that nothing exists.

## What is in the package

The import closure of the result, 47 modules (15050 lines of Lean) under their original module names.
`Zeta23/` is a subset of Anthropic's zeta-23-lean (Apache-2.0, `LICENSE.zeta23`, `NOTICE.zeta23`), ported to Lean
v4.35.0. Only Mathlib (pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`) is fetched at build time. Source commit: `05e0ea5a02a6bb4ab4aa8c5ad61a7e821f926b16`.

## Verify it

```
python3 check.py
```

It runs `lake exe cache get` and `lake build` (every module), then:

* `AxiomAudit.lean`: 239 `#print axioms` lines, one per declaration of the proof chain. PASS needs every one to
  report only standard axioms, and the set of reported names to equal the set listed.
* `PlantedSorry.lean`: a planted `sorry` that the audit must report as `sorryAx`, so the audit is shown able to fail.
* `controls/HardyOmegaFCPlant.lean`: 37 false variants (wrong exponents, signs and constants across both chains) that
  must fail at exactly the expected lines, beside true restatements, which must be accepted.
* `MANIFEST.sha256`: every checked file hashes to the shipped bytes.

It writes `CHECK_RESULT.json` and exits 0 only on PASS.

Statement fidelity against formal-conjectures itself (needs a clone of it):

```
git clone https://github.com/google-deepmind/formal-conjectures FC
git -C FC checkout ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8
python3 -I controls/hardy_omega_fc_fidelity.py FC --self-test
```

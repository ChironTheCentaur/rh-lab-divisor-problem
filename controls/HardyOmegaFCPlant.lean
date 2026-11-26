import HardyOmegaFC
set_option autoImplicit false
/-! PLANTED CONTROL: each plant must fail to compile (errors at lines 9, 13, 18, 22, 35, 38, 42, 57, 60, 63, 75, 77, 80, 83, 95, 97); the true restatements must pass. -/
open DirichletDivisorProblem DirichletDivisorProblem.HardyD1 Filter Complex MeasureTheory
open scoped Real

-- the reduction must not transfer to the exponent 1/3 (Δ = O(x^{1/3}) is known, so this would be false)
theorem plant1 (h : LowerBoundD) : ¬ (divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 3)) :=
  divisor_error_hardy_of_lowerBound h

-- item 1 with the wrong constant 2γ+1 in place of 2γ−1
theorem plant2 {s : ℂ} (hs : 1 < s.re) : G s = riemannZeta s ^ 2 / s - (1 / (s - 1) ^ 2 +
    (2 * (Real.eulerMascheroniConstant : ℂ) + 1) / (s - 1)) := by
  rw [mellin_divisorError_of_one_lt hs, P]

-- Plancherel with π in place of 2π
theorem plant3 (h : QuarterBigO) {σ : ℝ} (hσ : 1 / 4 < σ) :
    ∫ t : ℝ, ‖G (σ + t * I)‖ ^ 2 = π * ∫ u, ‖phi σ u‖ ^ 2 := (plancherel_G h hσ).2

-- the continuation below 1/4 (the hypothesis O(x^{1/4}) does not give it)
theorem plant4 (h : QuarterBigO) {s : ℂ} (hs : 1 / 5 < s.re) : DifferentiableAt ℂ G s :=
  differentiableAt_G h hs

theorem true1 (h : LowerBoundD) : ¬ (divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 4)) :=
  divisor_error_hardy_of_lowerBound h
theorem true2 {s : ℂ} (hs : 1 < s.re) : G s = riemannZeta s ^ 2 / s - (1 / (s - 1) ^ 2 +
    (2 * (Real.eulerMascheroniConstant : ℂ) - 1) / (s - 1)) := by
  rw [mellin_divisorError_of_one_lt hs, P]
theorem true3 (h : QuarterBigO) {σ : ℝ} (hσ : 1 / 4 < σ) :
    ∫ t : ℝ, ‖G (σ + t * I)‖ ^ 2 = 2 * π * ∫ u, ‖phi σ u‖ ^ 2 := (plancherel_G h hσ).2

-- D2 plants (namespace HardyD2): exponent 1−σ for 1/2−σ; ζ(s), ζ(1−s) swapped; D4 exponent −4σ+1 for −4σ
open DirichletDivisorProblem.HardyD2 in
theorem plant5 {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    |s.im| ^ (1 - s.re) / K ≤ ‖chi s‖ := norm_chi_ge h0 h1 ht
open DirichletDivisorProblem.HardyD2 in
theorem plant6 {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    |s.im| ^ (1 / 2 - s.re) / K * ‖riemannZeta s‖ ≤ ‖riemannZeta (1 - s)‖ := norm_zeta_ge h0 h1 ht
open DirichletDivisorProblem.HardyD2 in
theorem plant7 {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    |s.im| ^ (-4 * s.re + 1) / (2 * K ^ 4) * ‖riemannZeta (1 - s)‖ ^ 4 ≤ ‖riemannZeta s ^ 2 / s‖ ^ 2 :=
  norm_zeta_sq_div_sq_ge h0 h1 ht
open DirichletDivisorProblem.HardyD2 in
theorem true5 {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    |s.im| ^ (1 / 2 - s.re) / K ≤ ‖chi s‖ := norm_chi_ge h0 h1 ht
open DirichletDivisorProblem.HardyD2 in
theorem true6 {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    |s.im| ^ (1 / 2 - s.re) / K * ‖riemannZeta (1 - s)‖ ≤ ‖riemannZeta s‖ := norm_zeta_ge h0 h1 ht
open DirichletDivisorProblem.HardyD2 in
theorem true7 {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    |s.im| ^ (-4 * s.re) / (2 * K ^ 4) * ‖riemannZeta (1 - s)‖ ^ 4 ≤ ‖riemannZeta s ^ 2 / s‖ ^ 2 :=
  norm_zeta_sq_div_sq_ge h0 h1 ht

-- D3 plants (namespace HardyD3): error constant 4 for 40; fourth moment T/8 for T/16; σ range down to 1/2
open DirichletDivisorProblem.HardyD3 in
theorem plant8 {σ : ℝ} (h1 : 5 / 8 ≤ σ) (h2 : σ ≤ 3 / 4) {T : ℝ} (hT : 1 ≤ T) :
    ‖(∫ t in T..2 * T, riemannZeta ((σ : ℂ) + t * I)) - T‖ ≤ 4 * T ^ ((3 : ℝ) / 4) := first_moment h1 h2 hT
open DirichletDivisorProblem.HardyD3 in
theorem plant9 {σ : ℝ} (h1 : 5 / 8 ≤ σ) (h2 : σ ≤ 3 / 4) {T : ℝ} (hT : (80 : ℝ) ^ 4 ≤ T) :
    T / 8 ≤ ∫ t in T..2 * T, ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 4 := fourth_moment_ge h1 h2 hT
open DirichletDivisorProblem.HardyD3 in
theorem plant10 {σ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 3 / 4) {T : ℝ} (hT : (80 : ℝ) ^ 4 ≤ T) :
    T / 16 ≤ ∫ t in T..2 * T, ‖riemannZeta ((σ : ℂ) - t * I)‖ ^ 4 := fourth_moment_ge_neg h1 h2 hT
open DirichletDivisorProblem.HardyD3 in
theorem true8 {σ : ℝ} (h1 : 5 / 8 ≤ σ) (h2 : σ ≤ 3 / 4) {T : ℝ} (hT : 1 ≤ T) :
    ‖(∫ t in T..2 * T, riemannZeta ((σ : ℂ) + t * I)) - T‖ ≤ 40 * T ^ ((3 : ℝ) / 4) := first_moment h1 h2 hT
open DirichletDivisorProblem.HardyD3 in
theorem true9 {σ : ℝ} (h1 : 5 / 8 ≤ σ) (h2 : σ ≤ 3 / 4) {T : ℝ} (hT : (80 : ℝ) ^ 4 ≤ T) :
    T / 16 ≤ ∫ t in T..2 * T, ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 4 := fourth_moment_ge h1 h2 hT
open DirichletDivisorProblem.HardyD3 in
theorem true10 {σ : ℝ} (h1 : 5 / 8 ≤ σ) (h2 : σ ≤ 3 / 4) {T : ℝ} (hT : (80 : ℝ) ^ 4 ≤ T) :
    T / 16 ≤ ∫ t in T..2 * T, ‖riemannZeta ((σ : ℂ) - t * I)‖ ^ 4 := fourth_moment_ge_neg h1 h2 hT
-- D4 plants (final statement and glue)
theorem plant11 : ¬ (divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 3)) :=
  divisor_error_hardy
theorem plant12 : ¬ (divisorError =O[atTop] fun x => x ^ ((1 : ℝ) / 4)) :=
  divisor_error_hardy
open DirichletDivisorProblem.HardyD4 in
theorem plant13 {ε : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 4) (hi : Integrable (f ε)) : c ≤ ε * ∫ t, f ε t :=
  eps_mul_integral_ge h h' hi
open DirichletDivisorProblem.HardyD4 in
theorem plant14 {ε T : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 8) (hT : (80 : ℝ) ^ 3 ≤ T) :
    (2 * T) ^ (-4 * (1 / 4 + ε)) * T / (32 * HardyD2.K ^ 4) ≤ ∫ t in T..2 * T, f ε t := block_ge h h' hT
theorem true11 : ¬ (divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 4)) :=
  divisor_error_hardy
theorem true12 : LowerBoundD := DirichletDivisorProblem.HardyD4.lowerBoundD
open DirichletDivisorProblem.HardyD4 in
theorem true13 {ε : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 8) (hi : Integrable (f ε)) : c ≤ ε * ∫ t, f ε t :=
  eps_mul_integral_ge h h' hi
open DirichletDivisorProblem.HardyD4 in
theorem true14 {ε T : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 8) (hT : (80 : ℝ) ^ 4 ≤ T) :
    (2 * T) ^ (-4 * (1 / 4 + ε)) * T / (32 * HardyD2.K ^ 4) ≤ ∫ t in T..2 * T, f ε t := block_ge h h' hT
-- D0 plants (Dirichlet's O(√x))
theorem plant15 : divisorError =O[atTop] fun x => x ^ ((1 : ℝ) / 4) :=
  divisor_error_dirichlet
theorem plant16 {x : ℝ} (hx : 1 ≤ x) : |divisorError x| ≤ 13 * √x :=
  DirichletD0.abs_divisorError_le hx
theorem true15 : divisorError =O[atTop] fun x => Real.sqrt x :=
  divisor_error_dirichlet
theorem true16 {x : ℝ} (hx : 1 ≤ x) : |divisorError x| ≤ (13 + |2 * Real.eulerMascheroniConstant - 1|) * √x :=
  DirichletD0.abs_divisorError_le hx

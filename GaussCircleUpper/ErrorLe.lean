module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Data.Set.Card

@[expose] public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace GaussCircleUpper

abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- The half-open unit square centered at the integer lattice point `(m, n)` in `ℝ²`. -/
def unitSquare (p : ℤ × ℤ) : Set R2 :=
  { x : R2 | (p.1 : ℝ) - 1 / 2 ≤ x 0 ∧ x 0 < (p.1 : ℝ) + 1 / 2 ∧
             (p.2 : ℝ) - 1 / 2 ≤ x 1 ∧ x 1 < (p.2 : ℝ) + 1 / 2 }

private lemma measurableSet_unitSquare (p : ℤ × ℤ) : MeasurableSet (unitSquare p) := by
  have h0 : Measurable (fun x : R2 => x 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have h1 : Measurable (fun x : R2 => x 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  exact (measurableSet_le measurable_const h0).inter
    ((measurableSet_lt h0 measurable_const).inter
      ((measurableSet_le measurable_const h1).inter (measurableSet_lt h1 measurable_const)))

private lemma pairwiseDisjoint_unitSquare :
    Pairwise (Function.onFun Disjoint unitSquare) := by
  intro p q hpq
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hxp hxq
  apply hpq
  have h1 : p.1 = q.1 := by
    have ha : (p.1 : ℝ) - (q.1 : ℝ) < 1 := by linarith [hxp.1, hxq.2.1]
    have hb : (q.1 : ℝ) - (p.1 : ℝ) < 1 := by linarith [hxq.1, hxp.2.1]
    have h1' : p.1 - q.1 < 1 := by exact_mod_cast ha
    have h2' : q.1 - p.1 < 1 := by exact_mod_cast hb
    omega
  have h2 : p.2 = q.2 := by
    have ha : (p.2 : ℝ) - (q.2 : ℝ) < 1 := by linarith [hxp.2.2.1, hxq.2.2.2]
    have hb : (q.2 : ℝ) - (p.2 : ℝ) < 1 := by linarith [hxq.2.2.1, hxp.2.2.2]
    have h1' : p.2 - q.2 < 1 := by exact_mod_cast ha
    have h2' : q.2 - p.2 < 1 := by exact_mod_cast hb
    omega
  exact Prod.ext h1 h2

private lemma volume_unitSquare (p : ℤ × ℤ) : volume (unitSquare p) = 1 := by
  have hvp := PiLp.volume_preserving_ofLp (Fin 2)
  let box : Set (Fin 2 → ℝ) :=
    Set.univ.pi (fun i : Fin 2 =>
      Set.Ico (if i = 0 then (p.1 : ℝ) - 1 / 2 else (p.2 : ℝ) - 1 / 2)
              (if i = 0 then (p.1 : ℝ) + 1 / 2 else (p.2 : ℝ) + 1 / 2))
  have hpre : unitSquare p = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' box := by
    ext x
    simp only [unitSquare, box, mem_preimage, mem_univ_pi, mem_Ico, Fin.forall_fin_two,
      Fin.isValue, ↓reduceIte, one_ne_zero, mem_ofPred_eq]
    tauto
  rw [hpre, hvp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet]
  rw [Real.volume_pi_Ico]
  simp [Fin.prod_univ_two]
  norm_num

private lemma dist_le_of_mem_unitSquare {p : ℤ × ℤ} {x : R2} (hx : x ∈ unitSquare p) :
    dist x !₂[(p.1 : ℝ), (p.2 : ℝ)] ≤ √2 / 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 : |x 0 - (p.1 : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2.1]⟩
  have h1 : |x 1 - (p.2 : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
  have h0sq : (x 0 - (p.1 : ℝ)) ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq.2 (show |x 0 - (p.1 : ℝ)| ≤ |1 / 2| by norm_num; exact h0)
    nlinarith
  have h1sq : (x 1 - (p.2 : ℝ)) ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq.2 (show |x 1 - (p.2 : ℝ)| ≤ |1 / 2| by norm_num; exact h1)
    nlinarith
  have hsum : |x 0 - (p.1 : ℝ)| ^ 2 + |x 1 - (p.2 : ℝ)| ^ 2 ≤ 1 / 2 := by
    simp only [sq_abs]; linarith
  calc √(|x 0 - (p.1 : ℝ)| ^ 2 + |x 1 - (p.2 : ℝ)| ^ 2)
      ≤ √(1 / 2) := Real.sqrt_le_sqrt hsum
    _ = √2 / 2 := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
        field_simp
        rw [Real.sq_sqrt (by norm_num)]

private lemma latticeSet_finite (r : ℝ) :
    { p : ℤ × ℤ | !₂[(p.1 : ℝ), (p.2 : ℝ)] ∈ Metric.closedBall (0 : R2) r }.Finite := by
  have hsub : { p : ℤ × ℤ | !₂[(p.1 : ℝ), (p.2 : ℝ)] ∈ Metric.closedBall (0 : R2) r } ⊆
      (Set.Icc (⌊-r⌋ - 1) (⌈r⌉ + 1)) ×ˢ (Set.Icc (⌊-r⌋ - 1) (⌈r⌉ + 1)) := by
    intro p hp
    rw [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] at hp
    have h0 : |(p.1 : ℝ)| ≤ r := by
      have := PiLp.norm_apply_le !₂[(p.1 : ℝ), (p.2 : ℝ)] (0 : Fin 2)
      simpa using this.trans hp
    have h1 : |(p.2 : ℝ)| ≤ r := by
      have := PiLp.norm_apply_le !₂[(p.1 : ℝ), (p.2 : ℝ)] (1 : Fin 2)
      simpa using this.trans hp
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have : -r ≤ (p.1 : ℝ) := (abs_le.1 h0).1
      have : ⌊-r⌋ ≤ p.1 := Int.floor_le_iff.2 (by linarith)
      omega
    · have : (p.1 : ℝ) ≤ r := (abs_le.1 h0).2
      have : p.1 ≤ ⌈r⌉ := Int.le_ceil_iff.2 (by linarith)
      omega
    · have : -r ≤ (p.2 : ℝ) := (abs_le.1 h1).1
      have : ⌊-r⌋ ≤ p.2 := Int.floor_le_iff.2 (by linarith)
      omega
    · have : (p.2 : ℝ) ≤ r := (abs_le.1 h1).2
      have : p.2 ≤ ⌈r⌉ := Int.le_ceil_iff.2 (by linarith)
      omega
  exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset hsub

private lemma volume_closedBall_R2 (R : ℝ) (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : R2) R) = ENNReal.ofReal (π * R ^ 2) := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have h1 : (2 : ℝ) / 2 + 1 = ((1 : ℕ) : ℝ) + 1 := by norm_num
  rw [h1, Real.Gamma_nat_eq_factorial, Nat.factorial_one, Nat.cast_one, div_one,
    Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

theorem error_le_aux :
    ∀ᶠ r in atTop,
      |({ (m, n) : ℤ × ℤ | !₂[(m : ℝ), (n : ℝ)] ∈ Metric.closedBall (0 : R2) r }.ncard : ℝ) -
        π * r ^ 2| ≤ 2 * √2 * π * r := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  set S : Set (ℤ × ℤ) := { p : ℤ × ℤ | !₂[(p.1 : ℝ), (p.2 : ℝ)] ∈ Metric.closedBall (0 : R2) r }
  have hSfin : S.Finite := latticeSet_finite r
  have hUvol : volume (⋃ p ∈ S, unitSquare p) = (S.ncard : ENNReal) := by
    rw [measure_biUnion hSfin.countable
      (fun p _ q _ hpq => pairwiseDisjoint_unitSquare hpq)
      (fun p _ => measurableSet_unitSquare p)]
    simp only [volume_unitSquare]
    have : Fintype S := hSfin.fintype
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Set.ncard_eq_toFinset_card S hSfin, Set.Finite.card_toFinset]
  have hupper_sub : (⋃ p ∈ S, unitSquare p) ⊆ Metric.closedBall (0 : R2) (r + √2 / 2) := by
    intro x hx
    rcases mem_iUnion₂.1 hx with ⟨p, hp, hxp⟩
    dsimp only [S] at hp
    rw [mem_ofPred_eq, Metric.mem_closedBall] at hp
    rw [Metric.mem_closedBall]
    calc dist x 0 ≤ dist x !₂[(p.1 : ℝ), (p.2 : ℝ)] + dist !₂[(p.1 : ℝ), (p.2 : ℝ)] 0 :=
          dist_triangle _ _ _
      _ ≤ √2 / 2 + r := add_le_add (dist_le_of_mem_unitSquare hxp) hp
      _ = r + √2 / 2 := add_comm _ _
  have hsqrt2_le : √2 / 2 ≤ r := by
    have : √2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hlower_sub : Metric.closedBall (0 : R2) (r - √2 / 2) ⊆ (⋃ p ∈ S, unitSquare p) := by
    intro x hx
    let p : ℤ × ℤ := (⌊x 0 + 1 / 2⌋, ⌊x 1 + 1 / 2⌋)
    have hxp : x ∈ unitSquare p := by
      dsimp only [unitSquare, p, mem_ofPred_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith [Int.floor_le (x 0 + 1 / 2)]
      · linarith [Int.lt_floor_add_one (x 0 + 1 / 2)]
      · linarith [Int.floor_le (x 1 + 1 / 2)]
      · linarith [Int.lt_floor_add_one (x 1 + 1 / 2)]
    have hpS : p ∈ S := by
      dsimp only [S]
      rw [mem_ofPred_eq, Metric.mem_closedBall]
      rw [Metric.mem_closedBall] at hx
      calc dist !₂[(p.1 : ℝ), (p.2 : ℝ)] 0
          ≤ dist !₂[(p.1 : ℝ), (p.2 : ℝ)] x + dist x 0 := dist_triangle _ _ _
        _ = dist x !₂[(p.1 : ℝ), (p.2 : ℝ)] + dist x 0 := by rw [dist_comm]
        _ ≤ √2 / 2 + (r - √2 / 2) := add_le_add (dist_le_of_mem_unitSquare hxp) hx
        _ = r := by ring
    exact mem_iUnion₂.2 ⟨p, hpS, hxp⟩
  have hupper_vol : (S.ncard : ENNReal) ≤ ENNReal.ofReal (π * (r + √2 / 2) ^ 2) := by
    rw [← hUvol, ← volume_closedBall_R2 (r + √2 / 2) (by positivity)]
    exact measure_mono hupper_sub
  have hlower_vol : ENNReal.ofReal (π * (r - √2 / 2) ^ 2) ≤ (S.ncard : ENNReal) := by
    rw [← hUvol, ← volume_closedBall_R2 (r - √2 / 2) (by linarith)]
    exact measure_mono hlower_sub
  have hupper : (S.ncard : ℝ) ≤ π * (r + √2 / 2) ^ 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper_vol
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ π * (r + √2 / 2) ^ 2)] using this
  have hlower : π * (r - √2 / 2) ^ 2 ≤ (S.ncard : ℝ) := by
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top S.ncard) hlower_vol
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ π * (r - √2 / 2) ^ 2)] using this
  have hsq : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hpi : 0 < π := Real.pi_pos
  have hsqrt2 : 1 ≤ √2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [abs_le]
  constructor
  · nlinarith [hlower, hsq]
  · nlinarith [hupper, hsq]

end GaussCircleUpper

end

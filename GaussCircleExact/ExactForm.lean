module

public import GaussCircleExact.JacobiPart2
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

open Finset
open scoped Real

namespace GaussCircleExact

abbrev R2 := EuclideanSpace ℝ (Fin 2)

private lemma mem_closedBall_iff_sq_le {r : ℝ} (hr : 0 ≤ r) (m n : ℤ) :
    !₂[(m : ℝ), (n : ℝ)] ∈ Metric.closedBall (0 : R2) r ↔
      (m.natAbs ^ 2 + n.natAbs ^ 2 : ℕ) ≤ ⌊r ^ 2⌋₊ := by
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hnonneg : 0 ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
  rw [Real.sqrt_le_iff]
  constructor
  · intro h
    rw [Nat.le_floor_iff (sq_nonneg r)]
    push_cast
    simpa [sq_abs] using h.2
  · intro h
    refine ⟨hr, ?_⟩
    have h' := (Nat.le_floor_iff (sq_nonneg r)).1 h
    push_cast at h'
    simpa [sq_abs] using h'

private lemma floor_div_nat_eq (r : ℝ) (hr : 0 ≤ r) {d : ℕ} (hd : 0 < d) :
    ⌊r ^ 2 / (d : ℝ)⌋ = ((⌊r ^ 2⌋₊ / d : ℕ) : ℤ) := by
  set M : ℕ := ⌊r ^ 2⌋₊
  have hM1 : (M : ℝ) ≤ r ^ 2 := Nat.floor_le (sq_nonneg r)
  have hM2 : r ^ 2 < (M : ℝ) + 1 := Nat.lt_floor_add_one (r ^ 2)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hd_pos]
    have hmul : (M / d) * d ≤ M := Nat.div_mul_le_self M d
    have hmul' : ((M / d : ℕ) : ℝ) * d ≤ (M : ℝ) := by exact_mod_cast hmul
    rw [Int.cast_natCast]; linarith
  · rw [div_lt_iff₀ hd_pos]
    have hlt : M + 1 ≤ (M / d + 1) * d := by
      have := Nat.lt_mul_div_succ M hd
      rw [mul_comm] at this; omega
    have hlt' : (M : ℝ) + 1 ≤ ((M / d : ℕ) + 1 : ℝ) * d := by exact_mod_cast hlt
    rw [Int.cast_natCast]; linarith

private lemma card_multiples_Icc (M d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 M).filter (fun k => d ∣ k)).card = M / d := by
  have hbij : (Finset.Icc 1 M).filter (fun k => d ∣ k) =
      (Finset.Icc 1 (M / d)).image (fun q => d * q) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hk1, hkM⟩, ⟨q, rfl⟩⟩
      refine ⟨q, ⟨?_, ?_⟩, rfl⟩
      · by_contra hq0
        have : q = 0 := by omega
        rw [this, mul_zero] at hk1; omega
      · exact (Nat.le_div_iff_mul_le hd).2 (by rw [mul_comm]; exact hkM)
    · rintro ⟨q, ⟨hq1, hqM⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨q, rfl⟩⟩
      · exact Nat.mul_pos hd (by omega)
      · exact (Nat.le_div_iff_mul_le hd).1 hqM |> fun h => by rwa [mul_comm] at h
  rw [hbij, Finset.card_image_of_injOn (fun a _ b _ hab => mul_left_cancel₀ hd.ne' hab)]
  simp

private lemma double_sum_chi4 (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, chi4Sum k = ∑ d ∈ Finset.Icc 1 M, chi4 d * ((M / d : ℕ) : ℤ) := by
  simp only [chi4Sum]
  have hswap :
      ∑ k ∈ Finset.Icc 1 M, ∑ d ∈ k.divisors, chi4 d =
      ∑ k ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, if d ∣ k then chi4 d else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hdk, hk0⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
      have hdle : d ≤ k := Nat.le_of_dvd (by omega) hdk
      exact ⟨⟨hdpos, hdle.trans hk.2⟩, hdk⟩
    · rintro ⟨⟨_, _⟩, hdk⟩
      exact ⟨hdk, by omega⟩
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Icc] at hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, card_multiples_Icc M d hd.1]

private lemma sum_chi4_grouped (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, chi4 d * ((M / d : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (M + 1),
        (((M / (4 * i + 1) : ℕ) : ℤ) - ((M / (4 * i + 3) : ℕ) : ℤ)) := by
  have hext :
      ∑ d ∈ Finset.Icc 1 M, chi4 d * ((M / d : ℕ) : ℤ) =
      ∑ d ∈ Finset.range (4 * (M + 1)), chi4 d * ((M / d : ℕ) : ℤ) := by
    refine Finset.sum_subset ?_ ?_
    · intro d hd
      rw [mem_Icc] at hd; rw [mem_range]; omega
    · intro d hd hnot
      rw [mem_Icc] at hnot
      by_cases hd0 : d = 0
      · subst hd0; simp [chi4]
      · have hgt : M < d := by omega
        rw [Nat.div_eq_of_lt hgt]; simp
  rw [hext]
  clear hext
  induction (M + 1) with
  | zero => simp
  | succ N ih =>
    rw [show 4 * (N + 1) = 4 * N + 4 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h0 : chi4 (4 * N) = 0 := by simp [chi4]
    have h1 : chi4 (4 * N + 1) = 1 := by simp [chi4]
    have h2 : chi4 (4 * N + 2) = 0 := by simp [chi4]
    have h3 : chi4 (4 * N + 3) = -1 := by simp [chi4]
    rw [h0, h1, h2, h3]
    ring

theorem exact_form_floor_aux (r : ℝ) (hr : 0 ≤ r) :
    ({ (m, n) : ℤ × ℤ | !₂[(m : ℝ), (n : ℝ)] ∈ Metric.closedBall (0 : R2) r }.ncard : ℤ) =
      1 + 4 * ∑' (i : ℕ), (⌊r ^ 2 / (4 * (i : ℝ) + 1)⌋ - ⌊r ^ 2 / (4 * (i : ℝ) + 3)⌋) := by
  set M : ℕ := ⌊r ^ 2⌋₊
  -- Count lattice points by grouping by norm k ∈ {0, ..., M}
  let S : Set (ℤ × ℤ) :=
    { p : ℤ × ℤ | !₂[(p.1 : ℝ), (p.2 : ℝ)] ∈ Metric.closedBall (0 : R2) r }
  let Sfin : Finset (ℤ × ℤ) :=
    (Finset.range (M + 1)).biUnion (fun k => (normFinset k).image (fun z => (z.re, z.im)))
  have hSeq : S = (Sfin : Set (ℤ × ℤ)) := by
    ext ⟨m, n⟩
    simp only [S, Sfin, Set.mem_ofPred_eq, mem_coe, mem_biUnion, mem_range, mem_image,
      mem_normFinset, mem_closedBall_iff_sq_le hr]
    constructor
    · intro hle
      refine ⟨m.natAbs ^ 2 + n.natAbs ^ 2, Nat.lt_succ_of_le hle, ⟨m, n⟩, ?_, rfl⟩
      simp only [Zsqrtd.norm_def]
      zify; linarith [sq_abs m, sq_abs n]
    · rintro ⟨k, hk, z, hzn, hpair⟩
      have hm : z.re = m := congrArg Prod.fst hpair
      have hn : z.im = n := congrArg Prod.snd hpair
      rw [← hm, ← hn]
      have hsq : z.re.natAbs ^ 2 + z.im.natAbs ^ 2 = k := by
        zify
        have : z.re ^ 2 + z.im ^ 2 = (k : ℤ) := by simpa [Zsqrtd.norm_def, sq] using hzn
        linarith [sq_abs z.re, sq_abs z.im]
      omega
  have hSdisj : Set.PairwiseDisjoint (Finset.range (M + 1) : Set ℕ)
      (fun k => (normFinset k).image (fun z => (z.re, z.im))) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_image, mem_normFinset] at hp1 hp2
    rcases hp1 with ⟨z₁, hz1, rfl⟩
    rcases hp2 with ⟨z₂, hz2, heq⟩
    have hz : z₁ = z₂ := Zsqrtd.ext (congrArg Prod.fst heq).symm (congrArg Prod.snd heq).symm
    rw [hz] at hz1
    have : (k₁ : ℤ) = (k₂ : ℤ) := hz1.symm.trans hz2
    exact hne (Int.ofNat.inj this)
  have hScard : S.ncard = ∑ k ∈ Finset.range (M + 1), r2Count k := by
    rw [hSeq, Set.ncard_coe_finset, Finset.card_biUnion hSdisj]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [r2Count, Finset.card_image_of_injOn]
    intro z₁ _ z₂ _ heq
    exact Zsqrtd.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  have hr2_zero : r2Count 0 = 1 := by
    have h0 : normFinset 0 = {0} := by
      ext z; simp only [mem_normFinset, mem_singleton, Nat.cast_zero, GaussianInt.norm_eq_zero]
    rw [r2Count, h0, card_singleton]
  have hsum_split : (S.ncard : ℤ) = 1 + 4 * ∑ k ∈ Finset.Icc 1 M, chi4Sum k := by
    rw [hScard, Finset.sum_range_succ', hr2_zero, Nat.cast_add, Nat.cast_one, add_comm]
    congr 1
    have hIcc : Finset.Icc 1 M = (Finset.range M).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext k; simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro h; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [hIcc, Finset.sum_map, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.Embedding.coeFn_mk]
    exact r2Count_eq_four_mul_chi4Sum (Nat.succ_pos k)
  rw [hsum_split, double_sum_chi4, sum_chi4_grouped]
  congr 2
  rw [tsum_eq_sum (s := Finset.range (M + 1))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := floor_div_nat_eq r hr (d := 4 * i + 1) (by omega)
    have h3 := floor_div_nat_eq r hr (d := 4 * i + 3) (by omega)
    have hc1 : ((4 * i + 1 : ℕ) : ℝ) = 4 * (i : ℝ) + 1 := by push_cast; ring
    have hc3 : ((4 * i + 3 : ℕ) : ℝ) = 4 * (i : ℝ) + 3 := by push_cast; ring
    rw [hc1] at h1; rw [hc3] at h3
    rw [h1, h3]
  · intro i hi
    rw [mem_range, not_lt] at hi
    have h1 := floor_div_nat_eq r hr (d := 4 * i + 1) (by omega)
    have h3 := floor_div_nat_eq r hr (d := 4 * i + 3) (by omega)
    have hc1 : ((4 * i + 1 : ℕ) : ℝ) = 4 * (i : ℝ) + 1 := by push_cast; ring
    have hc3 : ((4 * i + 3 : ℕ) : ℝ) = 4 * (i : ℝ) + 3 := by push_cast; ring
    rw [hc1] at h1; rw [hc3] at h3
    rw [h1, h3, Nat.div_eq_of_lt (by omega : M < 4 * i + 1),
      Nat.div_eq_of_lt (by omega : M < 4 * i + 3)]
    simp

end GaussCircleExact

end

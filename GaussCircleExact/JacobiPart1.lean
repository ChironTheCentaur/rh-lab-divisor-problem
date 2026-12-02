module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open Finset

namespace GaussCircleExact

abbrev GI := GaussianInt

/-- The non-principal Dirichlet character mod 4: `1` at `1 mod 4`, `-1` at `3 mod 4`, `0` on evens. -/
def chi4 (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  unfold chi4
  have h : (m * n) % 4 = (m % 4 * (n % 4)) % 4 := Nat.mul_mod m n 4
  rw [h]
  have hm : m % 4 < 4 := Nat.mod_lt m (by decide)
  have hn : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (m % 4) <;> interval_cases (n % 4) <;> decide

lemma chi4_pow (p j : ℕ) : chi4 (p ^ j) = chi4 p ^ j := by
  induction j with
  | zero => simp [chi4]
  | succ k ih => rw [pow_succ, pow_succ, chi4_mul, ih]

/-- `d₁(n) - d₃(n) = ∑_{d ∣ n} χ₄(d)`. -/
def chi4Sum (n : ℕ) : ℤ := ∑ d ∈ n.divisors, chi4 d

lemma chi4Sum_one : chi4Sum 1 = 1 := by
  simp [chi4Sum, chi4]

lemma chi4Sum_mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    chi4Sum (m * n) = chi4Sum m * chi4Sum n := by
  simp only [chi4Sum]
  have hdiv : (m * n).divisors = (m.divisors ×ˢ n.divisors).image (fun p => p.1 * p.2) := by
    ext d
    simp only [Nat.mem_divisors, mem_image, mem_product]
    constructor
    · rintro ⟨hd, hmn0⟩
      have hm0 : m ≠ 0 := left_ne_zero_of_mul hmn0
      have hn0 : n ≠ 0 := right_ne_zero_of_mul hmn0
      refine ⟨(d.gcd m, d.gcd n), ⟨⟨Nat.gcd_dvd_right d m, hm0⟩, ⟨Nat.gcd_dvd_right d n, hn0⟩⟩, ?_⟩
      rw [← h.gcd_mul d, Nat.gcd_eq_left hd]
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hm0⟩, ⟨hb, hn0⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul ha hb, mul_ne_zero hm0 hn0⟩
  rw [hdiv, Finset.sum_image, Finset.sum_mul_sum, Finset.sum_product]
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => chi4_mul a b
  · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    simp only [mem_coe, mem_product, Nat.mem_divisors] at h1 h2
    have ha1 : a₁ ∣ a₂ :=
      (h.coprime_dvd_left h1.1.1 |>.coprime_dvd_right h2.2.1).dvd_of_dvd_mul_right ⟨b₁, heq.symm⟩
    have ha2 : a₂ ∣ a₁ :=
      (h.coprime_dvd_left h2.1.1 |>.coprime_dvd_right h1.2.1).dvd_of_dvd_mul_right ⟨b₂, heq⟩
    have ha : a₁ = a₂ := Nat.dvd_antisymm ha1 ha2
    have ha0 : a₂ ≠ 0 := by intro h0; rw [h0, zero_dvd_iff] at h2; exact h2.1.2 h2.1.1
    exact Prod.ext ha (mul_left_cancel₀ ha0 (by dsimp only at heq; rwa [ha] at heq))

lemma chi4Sum_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    chi4Sum (p ^ e) = ∑ j ∈ range (e + 1), chi4 p ^ j := by
  rw [chi4Sum, Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  exact chi4_pow p j

lemma chi4Sum_two_pow (e : ℕ) : chi4Sum (2 ^ e) = 1 := by
  rw [chi4Sum_prime_pow Nat.prime_two, Finset.sum_range_succ']
  simp [chi4]

lemma chi4Sum_prime_pow_mod_one {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) (e : ℕ) :
    chi4Sum (p ^ e) = (e + 1 : ℤ) := by
  rw [chi4Sum_prime_pow hp]
  have hc : chi4 p = 1 := by simp [chi4, h1]
  simp [hc]

lemma chi4Sum_prime_pow_mod_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (e : ℕ) :
    chi4Sum (p ^ e) = if Even e then 1 else 0 := by
  rw [chi4Sum_prime_pow hp]
  have hc : chi4 p = -1 := by simp [chi4, h3]
  simp_rw [hc]
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      rw [if_pos hk, if_neg hk1]
      have : (-1 : ℤ) ^ (k + 1) = -1 := by rw [pow_succ, hk.neg_one_pow]; ring
      rw [this]; ring
    · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      rw [if_neg hk, if_pos hk1, hk1.neg_one_pow]; ring

/-! ### First-quadrant canonical representatives in `ℤ[i]` -/

/-- The imaginary unit `i` in `ℤ[i]`. -/
def iUnit : GI := ⟨0, 1⟩

lemma iUnit_mul_re (z : GI) : (iUnit * z).re = -z.im := by
  change (0 : ℤ) * z.re + (-1) * 1 * z.im = -z.im; ring

lemma iUnit_mul_im (z : GI) : (iUnit * z).im = z.re := by
  change (0 : ℤ) * z.im + 1 * z.re = z.re; ring

lemma neg_iUnit_mul_re (z : GI) : (-iUnit * z).re = z.im := by
  rw [neg_mul]; simp [iUnit]

lemma neg_iUnit_mul_im (z : GI) : (-iUnit * z).im = -z.re := by
  rw [neg_mul]; simp [iUnit]

lemma mul_star_eq_norm (z : GI) : z * star z = (z.norm : GI) := by
  ext <;> simp [Zsqrtd.norm_def] <;> ring

lemma isUnit_iff_norm_eq_one (u : GI) : IsUnit u ↔ u.norm = 1 := by
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hmul := congrArg Zsqrtd.norm hv
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_one] at hmul
    exact Int.eq_one_of_mul_eq_one_right (GaussianInt.norm_nonneg u) hmul
  · intro h
    refine ⟨⟨u, star u, ?_, ?_⟩, rfl⟩
    · rw [mul_star_eq_norm, h]; rfl
    · rw [mul_comm, mul_star_eq_norm, h]; rfl

lemma unit_cases {u : GI} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = iUnit ∨ u = -iUnit := by
  have hn : u.norm = 1 := (isUnit_iff_norm_eq_one u).1 hu
  have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
    simpa [Zsqrtd.norm_def, sq] using hn
  have hre1 : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have him1 : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hre : u.re = 0 ∨ u.re = 1 ∨ u.re = -1 := by omega
  have him : u.im = 0 ∨ u.im = 1 ∨ u.im = -1 := by omega
  rcases hre with h | h | h <;> rcases him with k | k | k
  · nlinarith
  · right; right; left; ext <;> simp [iUnit, h, k]
  · right; right; right; ext <;> simp [iUnit, h, k]
  · left; ext <;> simp [h, k]
  · nlinarith
  · nlinarith
  · right; left; ext <;> simp [h, k]
  · nlinarith
  · nlinarith

/-- Canonical first-quadrant representative: `re > 0` and `im ≥ 0`. -/
def firstQuad (z : GI) : Prop := 0 < z.re ∧ 0 ≤ z.im

instance : DecidablePred firstQuad := fun z => inferInstanceAs (Decidable (0 < z.re ∧ 0 ≤ z.im))

/-- Rotate a nonzero Gaussian integer into the first quadrant. -/
def canon (z : GI) : GI :=
  if 0 < z.re ∧ 0 ≤ z.im then z
  else if 0 ≤ z.re ∧ z.im < 0 then iUnit * z
  else if z.re < 0 ∧ z.im ≤ 0 then -z
  else -iUnit * z

lemma canon_associated (z : GI) : Associated (canon z) z := by
  unfold canon
  split_ifs
  · exact Associated.refl z
  · refine ⟨⟨-iUnit, iUnit, by decide, by decide⟩, ?_⟩
    change (iUnit * z) * (-iUnit) = z
    have h : iUnit * (-iUnit) = 1 := by decide
    calc (iUnit * z) * (-iUnit) = (iUnit * (-iUnit)) * z := by ring
      _ = 1 * z := by rw [h]
      _ = z := one_mul z
  · exact ⟨⟨-1, -1, by decide, by decide⟩, by change (-z) * (-1) = z; ring⟩
  · refine ⟨⟨iUnit, -iUnit, by decide, by decide⟩, ?_⟩
    change (-iUnit * z) * iUnit = z
    have h : -iUnit * iUnit = 1 := by decide
    calc (-iUnit * z) * iUnit = (-iUnit * iUnit) * z := by ring
      _ = 1 * z := by rw [h]
      _ = z := one_mul z

lemma firstQuad_canon {z : GI} (hz : z ≠ 0) : firstQuad (canon z) := by
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h
    have h1 : z.re = 0 := by tauto
    have h2 : z.im = 0 := by tauto
    exact hz (Zsqrtd.ext h1 h2)
  unfold canon firstQuad
  split_ifs with h1 h2 h3
  · exact h1
  · constructor
    · rw [iUnit_mul_re]; omega
    · rw [iUnit_mul_im]; omega
  · constructor <;> simp <;> omega
  · constructor
    · rw [neg_iUnit_mul_re]; omega
    · rw [neg_iUnit_mul_im]; omega

lemma canon_norm (z : GI) : (canon z).norm = z.norm := by
  obtain ⟨u, hu⟩ := (canon_associated z).symm
  rw [← hu, Zsqrtd.norm_mul, (isUnit_iff_norm_eq_one u).1 u.isUnit, mul_one]

lemma eq_of_associated_of_firstQuad {z w : GI} (ha : Associated z w)
    (hz : firstQuad z) (hw : firstQuad w) : z = w := by
  obtain ⟨u, hu⟩ := ha
  rcases unit_cases u.isUnit with h | h | h | h
  · rw [← hu, h, mul_one]
  · exfalso
    have : w.re = -z.re := by rw [← hu, h]; simp
    linarith [hz.1, hw.1]
  · exfalso
    have hre : w.re = -z.im := by rw [← hu, h, mul_comm, iUnit_mul_re]
    linarith [hz.2, hw.1]
  · exfalso
    have him : w.im = -z.re := by rw [← hu, h, mul_comm, neg_iUnit_mul_im]
    linarith [hz.1, hw.2]

lemma canon_eq_iff_associated {z w : GI} (hz : z ≠ 0) (hw : w ≠ 0) :
    canon z = canon w ↔ Associated z w := by
  constructor
  · intro h
    exact (canon_associated z).symm.trans (h ▸ canon_associated w)
  · intro h
    exact eq_of_associated_of_firstQuad
      ((canon_associated z).trans (h.trans (canon_associated w).symm))
      (firstQuad_canon hz) (firstQuad_canon hw)

lemma canon_eq_self {z : GI} (hz : firstQuad z) : canon z = z := by
  unfold canon
  exact if_pos hz

/-- Finite bounding box for Gaussian integers of norm `k`. -/
def normFinset (k : ℕ) : Finset GI :=
  ((Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ (Finset.Icc (-(k : ℤ)) (k : ℤ))).image
    (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GI)) |>.filter (fun z => z.norm = (k : ℤ))

lemma mem_normFinset {k : ℕ} {z : GI} : z ∈ normFinset k ↔ z.norm = (k : ℤ) := by
  simp only [normFinset, mem_filter, mem_image, mem_product, mem_Icc, and_iff_right_iff_imp]
  intro h
  refine ⟨(z.re, z.im), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, Zsqrtd.ext rfl rfl⟩
  all_goals
    have hsq : z.re ^ 2 + z.im ^ 2 = (k : ℤ) := by simpa [Zsqrtd.norm_def, sq] using h
    nlinarith

/-- Finite set of first-quadrant Gaussian integers of norm `k`. -/
def fqFinset (k : ℕ) : Finset GI := (normFinset k).filter firstQuad

lemma mem_fqFinset {k : ℕ} {z : GI} : z ∈ fqFinset k ↔ z.norm = (k : ℤ) ∧ firstQuad z := by
  simp [fqFinset, mem_normFinset]

/-- `a(k)` = number of first-quadrant Gaussian integers of norm `k`. -/
def aCount (k : ℕ) : ℕ := (fqFinset k).card

/-- `r₂(k)` = number of Gaussian integers of norm `k`. -/
def r2Count (k : ℕ) : ℕ := (normFinset k).card

lemma r2Count_eq_four_mul_aCount {k : ℕ} (hk : 0 < k) : r2Count k = 4 * aCount k := by
  let U : Finset GI := {1, -1, iUnit, -iUnit}
  have hUcard : U.card = 4 := by decide
  have hbij : normFinset k = (U ×ˢ fqFinset k).image (fun p => p.1 * p.2) := by
    ext z
    simp only [mem_normFinset, mem_image, mem_product, mem_fqFinset]
    constructor
    · intro hz
      have hzne : z ≠ 0 := by
        intro h0; rw [h0, Zsqrtd.norm_zero] at hz; omega
      obtain ⟨u, hu⟩ := canon_associated z
      have huU : (u : GI) ∈ U := by
        rcases unit_cases u.isUnit with h | h | h | h <;> simp [U, h]
      refine ⟨(u, canon z), ⟨huU, ?_, firstQuad_canon hzne⟩, ?_⟩
      · rw [canon_norm, hz]
      · rw [mul_comm, hu]
    · rintro ⟨⟨u, w⟩, ⟨huU, hw, _⟩, rfl⟩
      have hun : u.norm = 1 := by
        simp only [U, mem_insert, mem_singleton] at huU
        rcases huU with rfl | rfl | rfl | rfl <;> decide
      rw [Zsqrtd.norm_mul, hun, one_mul, hw]
  have hinj : Set.InjOn (fun p : GI × GI => p.1 * p.2) (U ×ˢ fqFinset k : Finset _) := by
    rintro ⟨u₁, w₁⟩ h1 ⟨u₂, w₂⟩ h2 heq
    simp only [mem_coe, mem_product, mem_fqFinset] at h1 h2
    have hu1 : IsUnit u₁ := by
      simp only [U, mem_insert, mem_singleton] at h1
      rcases h1.1 with rfl | rfl | rfl | rfl <;>
        exact (isUnit_iff_norm_eq_one _).2 (by decide)
    have hu2 : IsUnit u₂ := by
      simp only [U, mem_insert, mem_singleton] at h2
      rcases h2.1 with rfl | rfl | rfl | rfl <;>
        exact (isUnit_iff_norm_eq_one _).2 (by decide)
    have hassoc : Associated w₁ w₂ := by
      refine ⟨hu1.unit * hu2.unit⁻¹, ?_⟩
      have : u₁ * w₁ = u₂ * w₂ := heq
      calc w₁ * (hu1.unit * hu2.unit⁻¹ : GIˣ)
          = (u₁ * w₁) * (hu2.unit⁻¹ : GIˣ) := by
            simp only [Units.val_mul, IsUnit.unit_spec]; ring
        _ = (u₂ * w₂) * (hu2.unit⁻¹ : GIˣ) := by rw [this]
        _ = w₂ := by
            have hinv : (hu2.unit⁻¹ : GIˣ) * u₂ = 1 := by
              simp [IsUnit.unit_spec]
            calc (u₂ * w₂) * (hu2.unit⁻¹ : GIˣ)
                = ((hu2.unit⁻¹ : GIˣ) * u₂) * w₂ := by ring
              _ = 1 * w₂ := by rw [hinv]
              _ = w₂ := one_mul w₂
    have hw : w₁ = w₂ := eq_of_associated_of_firstQuad hassoc h1.2.2 h2.2.2
    have hwne : w₂ ≠ 0 := by
      intro h0; rw [h0, Zsqrtd.norm_zero] at h2; omega
    have hu : u₁ = u₂ := mul_right_cancel₀ hwne (by dsimp only at heq; rwa [hw] at heq)
    exact Prod.ext hu hw
  rw [r2Count, aCount, hbij, Finset.card_image_of_injOn hinj, Finset.card_product, hUcard]

/-! ### Multiplicativity of `aCount` -/

private lemma isCoprime_of_norm_coprime {z w : GI} (h : Nat.Coprime z.norm.natAbs w.norm.natAbs) :
    IsCoprime z w := by
  have hz : (z.norm.natAbs : ℤ) = z.norm := GaussianInt.abs_natCast_norm z
  have hw : (w.norm.natAbs : ℤ) = w.norm := GaussianInt.abs_natCast_norm w
  have hbez := Nat.gcd_eq_gcd_ab z.norm.natAbs w.norm.natAbs
  rw [h.gcd_eq_one, Nat.cast_one, hz, hw] at hbez
  refine ⟨(Nat.gcdA z.norm.natAbs w.norm.natAbs : GI) * star z,
          (Nat.gcdB z.norm.natAbs w.norm.natAbs : GI) * star w, ?_⟩
  have hzmul : star z * z = (z.norm : GI) := by rw [mul_comm, mul_star_eq_norm]
  have hwmul : star w * w = (w.norm : GI) := by rw [mul_comm, mul_star_eq_norm]
  calc ((Nat.gcdA z.norm.natAbs w.norm.natAbs : GI) * star z) * z +
        ((Nat.gcdB z.norm.natAbs w.norm.natAbs : GI) * star w) * w
      = (Nat.gcdA z.norm.natAbs w.norm.natAbs : GI) * (z.norm : GI) +
        (Nat.gcdB z.norm.natAbs w.norm.natAbs : GI) * (w.norm : GI) := by
          rw [mul_assoc, hzmul, mul_assoc, hwmul]
    _ = ((z.norm * Nat.gcdA z.norm.natAbs w.norm.natAbs +
          w.norm * Nat.gcdB z.norm.natAbs w.norm.natAbs : ℤ) : GI) := by push_cast; ring
    _ = 1 := by rw [← hbez]; simp

lemma aCount_mul_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) :
    aCount (m * n) = aCount m * aCount n := by
  let f : GI × GI → GI := fun p => canon (p.1 * p.2)
  have hbij : fqFinset (m * n) = (fqFinset m ×ˢ fqFinset n).image f := by
    ext z
    simp only [mem_fqFinset, mem_image, mem_product]
    constructor
    · rintro ⟨hz, hfq⟩
      have hmn_pos : 0 < m * n := Nat.mul_pos hm hn
      have hzne : z ≠ 0 := by intro h0; rw [h0, Zsqrtd.norm_zero] at hz; omega
      let g₁ : GI := EuclideanDomain.gcd z (m : GI)
      let g₂ : GI := EuclideanDomain.gcd z (n : GI)
      have hg1_dvd_z : g₁ ∣ z := EuclideanDomain.gcd_dvd_left z (m : GI)
      have hg1_dvd_m : g₁ ∣ (m : GI) := EuclideanDomain.gcd_dvd_right z (m : GI)
      have hg2_dvd_z : g₂ ∣ z := EuclideanDomain.gcd_dvd_left z (n : GI)
      have hg2_dvd_n : g₂ ∣ (n : GI) := EuclideanDomain.gcd_dvd_right z (n : GI)
      have hcop_mn : IsCoprime (m : GI) (n : GI) := by
        have hbez := Nat.gcd_eq_gcd_ab m n
        rw [hmn.gcd_eq_one, Nat.cast_one] at hbez
        refine ⟨(Nat.gcdA m n : GI), (Nat.gcdB m n : GI), ?_⟩
        calc (Nat.gcdA m n : GI) * (m : GI) + (Nat.gcdB m n : GI) * (n : GI)
            = (((m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n : ℤ) : GI) := by
              push_cast; ring
          _ = 1 := by rw [← hbez]; simp
      have hcop_g12 : IsCoprime g₁ g₂ := by
        obtain ⟨a, b, hab⟩ := hcop_mn
        obtain ⟨c, hc⟩ := hg1_dvd_m
        obtain ⟨d, hd⟩ := hg2_dvd_n
        refine ⟨a * c, b * d, ?_⟩
        rw [hc, hd] at hab
        linear_combination hab
      have hg12_dvd_z : g₁ * g₂ ∣ z := hcop_g12.mul_dvd hg1_dvd_z hg2_dvd_z
      have hz_dvd_g12 : z ∣ g₁ * g₂ := by
        have hzm : z ∣ (m : GI) * (n : GI) := by
          refine ⟨star z, ?_⟩
          rw [mul_star_eq_norm, hz]; push_cast; rfl
        have hg1_eq : g₁ = z * EuclideanDomain.gcdA z (m : GI) +
            (m : GI) * EuclideanDomain.gcdB z (m : GI) :=
          EuclideanDomain.gcd_eq_gcd_ab z (m : GI)
        have h1 : z ∣ g₁ * (n : GI) := by
          rw [hg1_eq, add_mul, mul_assoc, mul_assoc]
          refine dvd_add (dvd_mul_right z _) ?_
          have hmn_dvd : z ∣ (m : GI) * (n : GI) * EuclideanDomain.gcdB z (m : GI) :=
            dvd_mul_of_dvd_left hzm _
          convert hmn_dvd using 1; ring
        have hg2_eq : g₂ = z * EuclideanDomain.gcdA z (n : GI) +
            (n : GI) * EuclideanDomain.gcdB z (n : GI) :=
          EuclideanDomain.gcd_eq_gcd_ab z (n : GI)
        rw [hg2_eq, mul_add]
        refine dvd_add (dvd_mul_of_dvd_right (dvd_mul_right z _) g₁) ?_
        rw [← mul_assoc]
        exact dvd_mul_of_dvd_left h1 _
      have hassoc : Associated (g₁ * g₂) z := associated_of_dvd_dvd hg12_dvd_z hz_dvd_g12
      have hgnorm : g₁.norm * g₂.norm = (m * n : ℤ) := by
        obtain ⟨u, hu⟩ := hassoc
        have := congrArg Zsqrtd.norm hu
        rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, (isUnit_iff_norm_eq_one u).1 u.isUnit, mul_one] at this
        simpa [hz] using this
      have hg1_norm_dvd : g₁.norm.natAbs ∣ m ^ 2 := by
        obtain ⟨q, hq⟩ := hg1_dvd_m
        have := congrArg Zsqrtd.norm hq
        rw [Zsqrtd.norm_mul] at this
        have hm2 : ((m : GI).norm) = (m : ℤ) ^ 2 := by simp [Zsqrtd.norm_def, sq]
        rw [hm2] at this
        refine ⟨q.norm.natAbs, ?_⟩
        zify
        rw [abs_of_nonneg (GaussianInt.norm_nonneg g₁), abs_of_nonneg (GaussianInt.norm_nonneg q)]
        exact this
      have hg2_norm_dvd : g₂.norm.natAbs ∣ n ^ 2 := by
        obtain ⟨q, hq⟩ := hg2_dvd_n
        have := congrArg Zsqrtd.norm hq
        rw [Zsqrtd.norm_mul] at this
        have hn2 : ((n : GI).norm) = (n : ℤ) ^ 2 := by simp [Zsqrtd.norm_def, sq]
        rw [hn2] at this
        refine ⟨q.norm.natAbs, ?_⟩
        zify
        rw [abs_of_nonneg (GaussianInt.norm_nonneg g₂), abs_of_nonneg (GaussianInt.norm_nonneg q)]
        exact this
      have hprod_nat : g₁.norm.natAbs * g₂.norm.natAbs = m * n := by
        zify
        rw [abs_of_nonneg (GaussianInt.norm_nonneg g₁), abs_of_nonneg (GaussianInt.norm_nonneg g₂)]
        exact hgnorm
      have hcop1n : Nat.Coprime g₁.norm.natAbs n :=
        (hmn.pow_left 2).coprime_dvd_left hg1_norm_dvd
      have hcop2m : Nat.Coprime g₂.norm.natAbs m :=
        (hmn.symm.pow_left 2).coprime_dvd_left hg2_norm_dvd
      have hg1_eq_m : g₁.norm.natAbs = m := by
        have h1 : g₁.norm.natAbs ∣ m :=
          hcop1n.dvd_of_dvd_mul_right ⟨g₂.norm.natAbs, hprod_nat.symm⟩
        have h2 : m ∣ g₁.norm.natAbs :=
          hcop2m.symm.dvd_of_dvd_mul_right ⟨n, hprod_nat⟩
        exact Nat.dvd_antisymm h1 h2
      have hg2_eq_n : g₂.norm.natAbs = n := by
        rw [hg1_eq_m] at hprod_nat
        exact Nat.eq_of_mul_eq_mul_left hm hprod_nat
      have hg1ne : g₁ ≠ 0 := by
        intro h0; rw [h0, Zsqrtd.norm_zero, Int.natAbs_zero] at hg1_eq_m; omega
      have hg2ne : g₂ ≠ 0 := by
        intro h0; rw [h0, Zsqrtd.norm_zero, Int.natAbs_zero] at hg2_eq_n; omega
      refine ⟨(canon g₁, canon g₂), ⟨⟨?_, firstQuad_canon hg1ne⟩, ⟨?_, firstQuad_canon hg2ne⟩⟩, ?_⟩
      · rw [canon_norm, ← GaussianInt.abs_natCast_norm g₁, hg1_eq_m]
      · rw [canon_norm, ← GaussianInt.abs_natCast_norm g₂, hg2_eq_n]
      · dsimp only [f]
        have h12 : Associated (canon g₁ * canon g₂) z :=
          ((canon_associated g₁).mul_mul (canon_associated g₂)).trans hassoc
        have hne12 : canon g₁ * canon g₂ ≠ 0 := mul_ne_zero
          (by intro h0; have := firstQuad_canon hg1ne; rw [h0] at this; exact lt_irrefl 0 this.1)
          (by intro h0; have := firstQuad_canon hg2ne; rw [h0] at this; exact lt_irrefl 0 this.1)
        exact eq_of_associated_of_firstQuad ((canon_associated _).trans h12) (firstQuad_canon hne12) hfq
    · rintro ⟨⟨z₁, z₂⟩, ⟨⟨hz1, hfq1⟩, ⟨hz2, hfq2⟩⟩, rfl⟩
      have hne : z₁ * z₂ ≠ 0 := mul_ne_zero
        (by intro h0; rw [h0] at hfq1; exact lt_irrefl 0 hfq1.1)
        (by intro h0; rw [h0] at hfq2; exact lt_irrefl 0 hfq2.1)
      refine ⟨?_, firstQuad_canon hne⟩
      rw [canon_norm, Zsqrtd.norm_mul, hz1, hz2]
      push_cast; rfl
  have hinj : Set.InjOn f (fqFinset m ×ˢ fqFinset n : Finset _) := by
    rintro ⟨z₁, z₂⟩ h1 ⟨w₁, w₂⟩ h2 heq
    simp only [mem_coe, mem_product, mem_fqFinset] at h1 h2
    have hne1 : z₁ * z₂ ≠ 0 := mul_ne_zero
      (by intro h0; rw [h0] at h1; exact lt_irrefl 0 h1.1.2.1)
      (by intro h0; rw [h0] at h1; exact lt_irrefl 0 h1.2.2.1)
    have hne2 : w₁ * w₂ ≠ 0 := mul_ne_zero
      (by intro h0; rw [h0] at h2; exact lt_irrefl 0 h2.1.2.1)
      (by intro h0; rw [h0] at h2; exact lt_irrefl 0 h2.2.2.1)
    have hassoc : Associated (z₁ * z₂) (w₁ * w₂) := (canon_eq_iff_associated hne1 hne2).1 heq
    have hdvd : z₁ ∣ w₁ * w₂ := (dvd_mul_right z₁ z₂).trans hassoc.dvd
    have hcop : IsCoprime z₁ w₂ := isCoprime_of_norm_coprime (by
      rw [h1.1.1, h2.2.1]; simpa using hmn)
    have hdvd1 : z₁ ∣ w₁ := hcop.dvd_of_dvd_mul_right hdvd
    obtain ⟨u, hu⟩ := hdvd1
    have hun : u.norm = 1 := by
      have := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_mul, h1.1.1, h2.1.1] at this
      have hm0 : (m : ℤ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hm0 (by linarith)
    have hz1w1 : z₁ = w₁ := eq_of_associated_of_firstQuad
      ⟨((isUnit_iff_norm_eq_one u).2 hun).unit, hu.symm⟩ h1.1.2 h2.1.2
    have hassoc2 : Associated z₂ w₂ := by
      rw [hz1w1] at hassoc
      have hw1ne : w₁ ≠ 0 := by intro h0; rw [h0] at h2; exact lt_irrefl 0 h2.1.2.1
      obtain ⟨v, hv⟩ := hassoc
      exact ⟨v, mul_left_cancel₀ hw1ne (by calc w₁ * (z₂ * v) = (w₁ * z₂) * v := by ring
        _ = w₁ * w₂ := hv)⟩
    exact Prod.ext hz1w1 (eq_of_associated_of_firstQuad hassoc2 h1.2.2 h2.2.2)
  rw [aCount, aCount, aCount, hbij, Finset.card_image_of_injOn hinj, Finset.card_product]

end GaussCircleExact

end

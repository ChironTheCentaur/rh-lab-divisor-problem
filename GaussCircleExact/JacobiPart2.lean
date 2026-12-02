module

public import GaussCircleExact.JacobiPart1

@[expose] public section

open Finset

namespace GaussCircleExact

lemma norm_pow_eq (z : GI) (k : ℕ) : (z ^ k).norm = z.norm ^ k := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

lemma prime_of_norm_prime {π : GI} {p : ℕ} (hp : p.Prime) (hnorm : π.norm = p) :
    Prime π := by
  have hirr : Irreducible π := by
    refine ⟨?_, ?_⟩
    · intro hu
      have := (isUnit_iff_norm_eq_one π).1 hu
      have := hp.one_lt
      omega
    · intro a b hab
      have hmul := congrArg Zsqrtd.norm hab
      rw [Zsqrtd.norm_mul, hnorm] at hmul
      have ha : a.norm.natAbs * b.norm.natAbs = p := by
        zify
        rw [abs_of_nonneg (GaussianInt.norm_nonneg a), abs_of_nonneg (GaussianInt.norm_nonneg b)]
        exact hmul.symm
      rcases (Nat.dvd_prime hp).1 ⟨b.norm.natAbs, ha.symm⟩ with h1 | h1
      · left
        rw [isUnit_iff_norm_eq_one, ← GaussianInt.abs_natCast_norm a, h1]; rfl
      · right
        have hb : b.norm.natAbs = 1 := by
          rw [h1] at ha
          exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using ha)
        rw [isUnit_iff_norm_eq_one, ← GaussianInt.abs_natCast_norm b, hb]; rfl
  exact UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr

lemma aCount_one : aCount 1 = 1 := by
  have h : fqFinset 1 = {1} := by
    ext z
    simp only [mem_fqFinset, mem_singleton]
    constructor
    · rintro ⟨hz, hfq⟩
      have hu : IsUnit z := (isUnit_iff_norm_eq_one z).2 hz
      rcases unit_cases hu with rfl | rfl | rfl | rfl
      · rfl
      · exfalso; simp [firstQuad] at hfq
      · exfalso; simp [firstQuad, iUnit] at hfq
      · exfalso; simp [firstQuad, iUnit] at hfq
    · rintro rfl
      exact ⟨by decide, by simp [firstQuad]⟩
  rw [aCount, h, card_singleton]

/-! ### Case 1: `p = 2` -/

def piTwo : GI := ⟨1, 1⟩

lemma piTwo_norm : piTwo.norm = 2 := by decide

lemma prime_piTwo : Prime piTwo := prime_of_norm_prime Nat.prime_two piTwo_norm

lemma star_piTwo_eq : star piTwo = -iUnit * piTwo := by decide

lemma associated_piTwo_pow {e : ℕ} {z : GI} (hz : z.norm = (2 ^ e : ℕ)) :
    Associated z (piTwo ^ e) := by
  induction e generalizing z with
  | zero =>
    simp only [pow_zero, Nat.cast_one] at hz ⊢
    exact associated_one_iff_isUnit.2 ((isUnit_iff_norm_eq_one z).2 hz)
  | succ k ih =>
    have h2dvd : (2 : GI) ∣ z * star z := by
      rw [mul_star_eq_norm, hz]
      refine ⟨((2 ^ k : ℕ) : GI), ?_⟩
      push_cast; ring
    have hpi_dvd_two : piTwo ∣ (2 : GI) := ⟨star piTwo, by rw [mul_star_eq_norm, piTwo_norm]; rfl⟩
    have hpi_dvd_mul : piTwo ∣ z * star z := hpi_dvd_two.trans h2dvd
    have hpi_dvd_z : piTwo ∣ z := by
      rcases prime_piTwo.dvd_or_dvd hpi_dvd_mul with h | h
      · exact h
      · obtain ⟨q, hq⟩ := h
        have hst : z = star piTwo * star q := by
          have := congrArg star hq
          simpa [star_mul, mul_comm] using this
        rw [hst, star_piTwo_eq]
        exact ⟨-iUnit * star q, by ring⟩
    obtain ⟨w, rfl⟩ := hpi_dvd_z
    have hwnorm : w.norm = (2 ^ k : ℕ) := by
      rw [Zsqrtd.norm_mul, piTwo_norm] at hz
      push_cast at hz ⊢
      rw [pow_succ'] at hz
      linarith
    have hw := ih hwnorm
    rw [pow_succ']
    exact (Associated.refl piTwo).mul_mul hw

lemma aCount_two_pow (e : ℕ) : aCount (2 ^ e) = 1 := by
  have hne : piTwo ^ e ≠ 0 := pow_ne_zero e (by decide)
  have h : fqFinset (2 ^ e) = {canon (piTwo ^ e)} := by
    ext z
    simp only [mem_fqFinset, mem_singleton]
    constructor
    · rintro ⟨hz, hfq⟩
      exact eq_of_associated_of_firstQuad
        ((associated_piTwo_pow hz).trans (canon_associated _).symm)
        hfq (firstQuad_canon hne)
    · rintro rfl
      refine ⟨?_, firstQuad_canon hne⟩
      rw [canon_norm, norm_pow_eq, piTwo_norm]
      push_cast; rfl
  rw [aCount, h, card_singleton]

/-! ### Case 2: `p ≡ 3 [MOD 4]` -/

lemma prime_nat_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) :
    Prime (p : GI) := by
  have hirr : Irreducible (p : GI) := by
    refine ⟨?_, ?_⟩
    · intro hu
      have hn := (isUnit_iff_norm_eq_one (p : GI)).1 hu
      have hp2 : ((p : GI).norm) = (p : ℤ) ^ 2 := by simp [Zsqrtd.norm_def, sq]
      rw [hp2] at hn
      have := hp.two_le
      nlinarith
    · intro a b hab
      have hmul := congrArg Zsqrtd.norm hab
      have hp2 : ((p : GI).norm) = (p : ℤ) ^ 2 := by simp [Zsqrtd.norm_def, sq]
      rw [hp2, Zsqrtd.norm_mul] at hmul
      have hnat : a.norm.natAbs * b.norm.natAbs = p ^ 2 := by
        zify
        rw [abs_of_nonneg (GaussianInt.norm_nonneg a), abs_of_nonneg (GaussianInt.norm_nonneg b)]
        exact hmul.symm
      have hdvd : a.norm.natAbs ∣ p ^ 2 := ⟨b.norm.natAbs, hnat.symm⟩
      rcases (Nat.dvd_prime_pow hp).1 hdvd with ⟨j, hjle, hj⟩
      interval_cases j
      · left
        rw [isUnit_iff_norm_eq_one, ← GaussianInt.abs_natCast_norm a, hj]; simp
      · exfalso
        have hsq : a.re ^ 2 + a.im ^ 2 = (p : ℤ) := by
          have : a.norm = (p : ℤ) := by
            rw [← GaussianInt.abs_natCast_norm a, hj]; simp
          simpa [Zsqrtd.norm_def, sq] using this
        have hmod := congrArg (· % 4) hsq
        have hpmod : (p : ℤ) % 4 = 3 := by omega
        have h1 : (a.re ^ 2) % 4 = 0 ∨ (a.re ^ 2) % 4 = 1 := by
          have : a.re % 4 = 0 ∨ a.re % 4 = 1 ∨ a.re % 4 = 2 ∨ a.re % 4 = 3 := by omega
          rcases this with h | h | h | h <;> rw [sq, Int.mul_emod, h] <;> decide
        have h2 : (a.im ^ 2) % 4 = 0 ∨ (a.im ^ 2) % 4 = 1 := by
          have : a.im % 4 = 0 ∨ a.im % 4 = 1 ∨ a.im % 4 = 2 ∨ a.im % 4 = 3 := by omega
          rcases this with h | h | h | h <;> rw [sq, Int.mul_emod, h] <;> decide
        rw [Int.add_emod, hpmod] at hmod
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at hmod <;>
          norm_num at hmod
      · right
        have hb : b.norm.natAbs = 1 := by
          rw [hj] at hnat
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by simpa using hnat)
        rw [isUnit_iff_norm_eq_one, ← GaussianInt.abs_natCast_norm b, hb]; simp
  exact UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr

lemma aCount_prime_pow_mod_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (e : ℕ) :
    aCount (p ^ e) = if Even e then 1 else 0 := by
  have hpp : Prime (p : GI) := prime_nat_of_mod_four_eq_three hp h3
  induction e using Nat.strong_induction_on with
  | h e ih =>
    match e with
    | 0 => simp [aCount_one]
    | 1 =>
      have hemp : fqFinset (p ^ 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rw [mem_fqFinset, pow_one] at hz
        have hpdvd : (p : GI) ∣ z * star z := by
          rw [mul_star_eq_norm, hz.1]
          push_cast; exact dvd_rfl
        have hpdvdz : (p : GI) ∣ z := by
          rcases hpp.dvd_or_dvd hpdvd with h | h
          · exact h
          · obtain ⟨q, hq⟩ := h
            have := congrArg star hq
            have hst : star (p : GI) = (p : GI) := by simp
            rw [star_mul, hst, star_star] at this
            exact ⟨star q, by rw [this, mul_comm]⟩
        obtain ⟨q, rfl⟩ := hpdvdz
        have hnorm := hz.1
        rw [Zsqrtd.norm_mul] at hnorm
        have hp2 : ((p : GI).norm) = (p : ℤ) ^ 2 := by simp [Zsqrtd.norm_def, sq]
        rw [hp2] at hnorm
        have hq0 := GaussianInt.norm_nonneg q
        have hqpos : 0 < q.norm := by
          by_contra h
          have : q.norm = 0 := by linarith
          rw [this, mul_zero] at hnorm
          have := hp.pos; omega
        have := hp.two_le
        nlinarith
      rw [aCount, hemp, card_empty]
      simp
    | k + 2 =>
      have hbij : fqFinset (p ^ (k + 2)) = (fqFinset (p ^ k)).image (fun z => (p : GI) * z) := by
        ext z
        simp only [mem_fqFinset, mem_image]
        constructor
        · rintro ⟨hz, hfq⟩
          have hpdvd : (p : GI) ∣ z * star z := by
            rw [mul_star_eq_norm, hz]
            refine ⟨((p ^ (k + 1) : ℕ) : GI), ?_⟩
            push_cast; ring
          have hpdvdz : (p : GI) ∣ z := by
            rcases hpp.dvd_or_dvd hpdvd with h | h
            · exact h
            · obtain ⟨q, hq⟩ := h
              have := congrArg star hq
              have hst : star (p : GI) = (p : GI) := by simp
              rw [star_mul, hst, star_star] at this
              exact ⟨star q, by rw [this, mul_comm]⟩
          obtain ⟨w, rfl⟩ := hpdvdz
          have hp2 : ((p : GI).norm) = (p : ℤ) ^ 2 := by simp [Zsqrtd.norm_def, sq]
          have hwnorm : w.norm = (p ^ k : ℕ) := by
            rw [Zsqrtd.norm_mul, hp2] at hz
            have hp0 : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
            apply mul_left_cancel₀ hp0
            push_cast at hz ⊢
            rw [pow_add, pow_two] at hz
            linear_combination hz
          have hwfq : firstQuad w := by
            have hppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
            have hre : ((p : GI) * w).re = p * w.re := by simp
            have him : ((p : GI) * w).im = p * w.im := by simp
            exact ⟨by nlinarith [hfq.1], by nlinarith [hfq.2]⟩
          exact ⟨w, ⟨hwnorm, hwfq⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hwfq⟩, rfl⟩
          have hp2 : ((p : GI).norm) = (p : ℤ) ^ 2 := by simp [Zsqrtd.norm_def, sq]
          have hppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
          refine ⟨?_, ?_⟩
          · rw [Zsqrtd.norm_mul, hp2, hw]; push_cast; ring
          · constructor
            · change ((p : GI) * w).re > 0
              have : ((p : GI) * w).re = p * w.re := by simp
              nlinarith [hwfq.1]
            · change 0 ≤ ((p : GI) * w).im
              have : ((p : GI) * w).im = p * w.im := by simp
              nlinarith [hwfq.2]
      have hinj : Set.InjOn (fun z : GI => (p : GI) * z) (fqFinset (p ^ k) : Finset _) := by
        intro a _ b _ hab
        exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) hab
      rw [aCount, hbij, Finset.card_image_of_injOn hinj]
      change aCount (p ^ k) = _
      rw [ih k (by omega)]
      simp [Nat.even_add]

/-! ### Case 3: `p ≡ 1 [MOD 4]` -/

lemma not_associated_star_of_norm_prime_mod_one {π : GI} {p : ℕ} (hp : p.Prime)
    (h1 : p % 4 = 1) (hnorm : π.norm = p) : ¬ Associated π (star π) := by
  rintro ⟨u, hu⟩
  have hsq : π.re ^ 2 + π.im ^ 2 = (p : ℤ) := by simpa [Zsqrtd.norm_def, sq] using hnorm
  rcases unit_cases u.isUnit with h | h | h | h
  · rw [h, mul_one] at hu
    have him : π.im = -π.im := congrArg Zsqrtd.im hu
    have him0 : π.im = 0 := by omega
    rw [him0] at hsq
    have hsq' : π.re.natAbs ^ 2 = p := by zify; linarith [sq_abs π.re]
    have hdvd : π.re.natAbs ∣ p := ⟨π.re.natAbs, by rw [← hsq', sq]⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h0 | h0 <;> nlinarith [hp.two_le]
  · rw [h] at hu
    have hre : -π.re = π.re := by simpa using congrArg Zsqrtd.re hu
    have hre0 : π.re = 0 := by omega
    rw [hre0] at hsq
    have hsq' : π.im.natAbs ^ 2 = p := by zify; linarith [sq_abs π.im]
    have hdvd : π.im.natAbs ∣ p := ⟨π.im.natAbs, by rw [← hsq', sq]⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h0 | h0 <;> nlinarith [hp.two_le]
  · rw [h, mul_comm] at hu
    have hre : -π.im = π.re := by
      have := congrArg Zsqrtd.re hu
      simpa [iUnit] using this
    rw [← hre] at hsq
    have h2 : 2 * π.im ^ 2 = (p : ℤ) := by linarith
    omega
  · rw [h, mul_comm] at hu
    have hre : π.im = π.re := by
      have := congrArg Zsqrtd.re hu
      simpa [iUnit] using this
    rw [← hre] at hsq
    have h2 : 2 * π.im ^ 2 = (p : ℤ) := by linarith
    omega

lemma exists_pow_split {π : GI} {p : ℕ} (hp : p.Prime) (hnorm : π.norm = p) :
    ∀ {e : ℕ} {z : GI}, z.norm = (p ^ e : ℕ) →
      ∃ j ≤ e, Associated z (π ^ j * star π ^ (e - j)) := by
  have hpi : Prime π := prime_of_norm_prime hp hnorm
  have hspi : Prime (star π) := prime_of_norm_prime hp (by simpa [Zsqrtd.norm_conj] using hnorm)
  intro e
  induction e with
  | zero =>
    intro z hz
    refine ⟨0, le_rfl, ?_⟩
    simp only [pow_zero, mul_one, Nat.cast_one] at hz ⊢
    exact associated_one_iff_isUnit.2 ((isUnit_iff_norm_eq_one z).2 hz)
  | succ k ih =>
    intro z hz
    have hp_dvd : (p : GI) ∣ z * star z := by
      rw [mul_star_eq_norm, hz]
      refine ⟨((p ^ k : ℕ) : GI), ?_⟩
      push_cast; ring
    have hpi_dvd_p : π ∣ (p : GI) := ⟨star π, by rw [mul_star_eq_norm, hnorm]; push_cast; rfl⟩
    have hpi_dvd_mul : π ∣ z * star z := hpi_dvd_p.trans hp_dvd
    rcases hpi.dvd_or_dvd hpi_dvd_mul with h | h
    · obtain ⟨w, rfl⟩ := h
      have hwnorm : w.norm = (p ^ k : ℕ) := by
        rw [Zsqrtd.norm_mul, hnorm] at hz
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        apply mul_left_cancel₀ hp0
        push_cast at hz ⊢
        rw [pow_succ'] at hz; linarith
      obtain ⟨j, hj, hw⟩ := ih hwnorm
      refine ⟨j + 1, Nat.succ_le_succ hj, ?_⟩
      have hsub : k + 1 - (j + 1) = k - j := by omega
      rw [hsub, pow_succ', mul_assoc]
      exact (Associated.refl π).mul_mul hw
    · obtain ⟨q, hq⟩ := h
      have hsp_dvd_z : star π ∣ z := by
        have := congrArg star hq
        rw [star_mul, star_star] at this
        exact ⟨star q, by rw [this, mul_comm]⟩
      obtain ⟨w, rfl⟩ := hsp_dvd_z
      have hwnorm : w.norm = (p ^ k : ℕ) := by
        rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hnorm] at hz
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        apply mul_left_cancel₀ hp0
        push_cast at hz ⊢
        rw [pow_succ'] at hz; linarith
      obtain ⟨j, hj, hw⟩ := ih hwnorm
      refine ⟨j, Nat.le_succ_of_le hj, ?_⟩
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, pow_succ', show π ^ j * (star π * star π ^ (k - j)) =
          star π * (π ^ j * star π ^ (k - j)) by ring]
      exact (Associated.refl (star π)).mul_mul hw

lemma aCount_prime_pow_mod_one {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) (e : ℕ) :
    aCount (p ^ e) = e + 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  let π : GI := ⟨x, y⟩
  have hnorm : π.norm = p := by
    simp only [Zsqrtd.norm_def, π]
    zify at hxy
    nlinarith
  have hpi : Prime π := prime_of_norm_prime hp hnorm
  have hnot : ¬ Associated π (star π) := not_associated_star_of_norm_prime_mod_one hp h1 hnorm
  have hpi_ne : π ≠ 0 := hpi.ne_zero
  have hspi_ne : star π ≠ 0 := by intro h0; apply hpi_ne; simpa using congrArg star h0
  let f : ℕ → GI := fun j => canon (π ^ j * star π ^ (e - j))
  have hbij : fqFinset (p ^ e) = (range (e + 1)).image f := by
    ext z
    simp only [mem_fqFinset, mem_image, mem_range]
    constructor
    · rintro ⟨hz, hfq⟩
      obtain ⟨j, hj, hassoc⟩ := exists_pow_split hp hnorm hz
      refine ⟨j, Nat.lt_succ_of_le hj, ?_⟩
      dsimp only [f]
      have hne : π ^ j * star π ^ (e - j) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hpi_ne) (pow_ne_zero _ hspi_ne)
      exact eq_of_associated_of_firstQuad
        ((canon_associated _).trans hassoc.symm) (firstQuad_canon hne) hfq
    · rintro ⟨j, hj, rfl⟩
      have hjle : j ≤ e := Nat.le_of_lt_succ hj
      have hne : π ^ j * star π ^ (e - j) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hpi_ne) (pow_ne_zero _ hspi_ne)
      refine ⟨?_, firstQuad_canon hne⟩
      rw [canon_norm, Zsqrtd.norm_mul, norm_pow_eq, norm_pow_eq, Zsqrtd.norm_conj, hnorm,
        ← pow_add, Nat.add_sub_of_le hjle]
      push_cast; rfl
  have hinj : Set.InjOn f (range (e + 1) : Finset ℕ) := by
    have hcontra : ∀ {a b : ℕ}, a < b →
        Associated (π ^ a * star π ^ (e - a)) (π ^ b * star π ^ (e - b)) → False := by
      intro a b hlt hassoc
      have hdvd : π ^ b ∣ π ^ a * star π ^ (e - a) :=
        (dvd_mul_right _ _).trans hassoc.symm.dvd
      have hdvd1 : π ∣ star π ^ (e - a) := by
        have hsplit : π ^ b = π ^ a * (π * π ^ (b - a - 1)) := by
          rw [← pow_succ', ← pow_add]
          congr 1; omega
        rw [hsplit] at hdvd
        have hdvd' : π * π ^ (b - a - 1) ∣ star π ^ (e - a) :=
          (mul_dvd_mul_iff_left (pow_ne_zero a hpi_ne)).1 hdvd
        exact (dvd_mul_right π _).trans hdvd'
      have hpi_dvd_spi : π ∣ star π := hpi.dvd_of_dvd_pow hdvd1
      obtain ⟨u, hu⟩ := hpi_dvd_spi
      have hun : u.norm = 1 := by
        have := congrArg Zsqrtd.norm hu
        rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hnorm] at this
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        exact mul_left_cancel₀ hp0 (by linarith)
      exact hnot ⟨((isUnit_iff_norm_eq_one u).2 hun).unit, hu.symm⟩
    intro j₁ h1j j₂ h2j heq
    have hne1 : π ^ j₁ * star π ^ (e - j₁) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hpi_ne) (pow_ne_zero _ hspi_ne)
    have hne2 : π ^ j₂ * star π ^ (e - j₂) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hpi_ne) (pow_ne_zero _ hspi_ne)
    have hassoc : Associated (π ^ j₁ * star π ^ (e - j₁)) (π ^ j₂ * star π ^ (e - j₂)) :=
      (canon_eq_iff_associated hne1 hne2).1 heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hcontra hlt hassoc
    · exact hcontra hlt hassoc.symm
  rw [aCount, hbij, Finset.card_image_of_injOn hinj, Finset.card_range]

/-! ### Full Jacobi Two-Square Theorem: `r₂(n) = 4 ∑_{d ∣ n} χ₄(d)` -/

lemma aCount_eq_chi4Sum {n : ℕ} (hn : 0 < n) : (aCount n : ℤ) = chi4Sum n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · rw [h1, aCount_one, chi4Sum_one]; rfl
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd h1
      let e := n.factorization p
      have he : 0 < e := hp.factorization_pos_of_dvd hn.ne' hpdvd
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      let m := n / p ^ e
      have hm_eq : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hpe_dvd) (pow_pos hp.pos e)
      have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
      have hcop : Nat.Coprime (p ^ e) m := by
        have hnot : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn.ne'
        exact (hp.coprime_iff_not_dvd.2 hnot).pow_left e
      have hpe_eq : (aCount (p ^ e) : ℤ) = chi4Sum (p ^ e) := by
        by_cases hp2 : p = 2
        · rw [hp2, aCount_two_pow, chi4Sum_two_pow]; rfl
        · obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
          have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
          rcases hmod4 with hm1 | hm3
          · rw [aCount_prime_pow_mod_one hp hm1, chi4Sum_prime_pow_mod_one hp hm1]; push_cast; rfl
          · rw [aCount_prime_pow_mod_three hp hm3, chi4Sum_prime_pow_mod_three hp hm3]
            split_ifs <;> rfl
      have hm_lt : m < n := by
        have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt he.ne'
        nlinarith
      rw [← hm_eq, aCount_mul_of_coprime hpe_pos hm_pos hcop, Nat.cast_mul,
        chi4Sum_mul_of_coprime hcop, hpe_eq, ih m hm_lt hm_pos]

theorem r2Count_eq_four_mul_chi4Sum {n : ℕ} (hn : 0 < n) :
    (r2Count n : ℤ) = 4 * chi4Sum n := by
  rw [r2Count_eq_four_mul_aCount hn, Nat.cast_mul, aCount_eq_chi4Sum hn]
  rfl

end GaussCircleExact

end

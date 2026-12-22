module

public import PaperLib.Algebra.VectorLattice.OrderIdealRpow

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Lattice
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Order Continuity and Homogeneity of Principal-Ideal Real Powers

This module establishes positive homogeneity and order continuity from below for the principal-ideal
real power functional calculus `idealRpow e x q` (`q > 0`) on `principalOrderIdeal e` in a Dedekind
complete real vector lattice `E`:

1. **Joint Freudenthal step approximation** (`VectorLattice.freudenthalStep_joint_step`): any two
   elements `x, y : E` admit simultaneous Freudenthal step representations over a common finite
   orthogonal partition of `e`.
2. **Positive homogeneity** (`VectorLattice.idealRpow_smul`): `idealRpow e (c • x) q = (c ^ q) •
   idealRpow e x q` for `c ≥ 0`, `0 ≤ x ∈ principalOrderIdeal e`, and `q > 0`.
3. **Sublinear Hölder-type bound for `0 < q ≤ 1`**
   (`VectorLattice.idealRpow_sub_le_linear_of_le_one`):
   `idealRpow e y q - idealRpow e x q ≤ (δ ^ (q - 1)) • (y - x) + (δ ^ q) • e` for `0 ≤ x ≤ y`
   in `principalOrderIdeal e` and `δ > 0`.
4. **Order continuity from below** (`VectorLattice.idealRpow_orderContinuous_below`): if
   `IsLUB (Set.range x) a` in `(principalOrderIdeal e)⁺`, then
   `IsLUB (Set.range fun i ↦ idealRpow e (x i) q) (idealRpow e a q)` for all `q > 0`.

## Main declarations

- `VectorLattice.freudenthalStep_joint_step`
- `VectorLattice.idealRpow_smul`
- `VectorLattice.idealRpow_sub_le_linear_of_le_one`
- `VectorLattice.idealRpow_orderContinuous_below`

## References

* Youssef Azouzi, Marwa Masmoudi, *Some characterizations of ergodicity in Riesz spaces*,
  arXiv:2312.12454 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace VectorLattice

open PaperLib.VectorLattice

section BasicLatticeHelpers

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]

private lemma add_eq_sup_of_disjoint_irc {a b : X} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : Disjoint a b) : a + b = a ⊔ b := by
  have hinf : a ⊓ b = 0 := (disjoint_iff_of_nonneg ha hb).mp hab
  have hdiff : a + b - (a ⊔ b) = a ⊓ b := by
    calc a + b - (a ⊔ b) = a + b + (-a ⊓ -b) := by rw [sub_eq_add_neg, neg_sup]
      _ = (a + b + -a) ⊓ (a + b + -b) := add_inf _ _ _
      _ = b ⊓ a := by simp
      _ = a ⊓ b := inf_comm _ _
  rw [hinf] at hdiff
  exact sub_eq_zero.mp hdiff

private lemma disjoint_of_le_of_nonneg_irc {a b c d : X} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hbd : b ≤ d) (hcd : Disjoint c d) : Disjoint a b :=
  disjoint_of_abs_le_left (by rw [abs_of_nonneg ha]; exact hac.trans (le_abs_self c))
    (disjoint_of_abs_le_right (by rw [abs_of_nonneg hb]; exact hbd.trans (le_abs_self d)) hcd)

private lemma disjoint_sum_of_disjoint_irc {ι : Type*} {x : X} (s : Finset ι) (f : ι → X)
    (h : ∀ j ∈ s, Disjoint x (f j)) : Disjoint x (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t hb ih =>
    rw [Finset.sum_insert hb]
    exact disjoint_add_right (h b (Finset.mem_insert_self b t))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end BasicLatticeHelpers

section IdealRpowContinuity

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X]

omit [IsDedekindComplete X] in
private lemma isGLB_smul_sub_of_isLUB_irc {ι : Type*} [Nonempty ι] {x : ι → X} {a : X}
    (hlub : IsLUB (Set.range x) a) {c : ℝ} (hc : 0 ≤ c) :
    IsGLB (Set.range fun i ↦ c • (a - x i)) 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨by rintro _ ⟨i, rfl⟩; exact smul_nonneg hc (sub_nonneg.mpr (hlub.1 ⟨i, rfl⟩)),
    fun z hz ↦ ?_⟩
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa using hz ⟨i₀, rfl⟩
  · have hub : a - c⁻¹ • z ∈ upperBounds (Set.range x) := by
      rintro _ ⟨i, rfl⟩
      have hzi : z ≤ c • (a - x i) := hz ⟨i, rfl⟩
      have h1 : c⁻¹ • z ≤ a - x i := by
        calc c⁻¹ • z ≤ c⁻¹ • (c • (a - x i)) := smul_le_smul_of_nonneg_left hzi (by positivity)
          _ = a - x i := by rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
      exact le_sub_comm.mp h1
    have hle0 : c⁻¹ • z ≤ 0 := by
      have hsub := sub_le_sub_left (hlub.2 hub) a; rwa [sub_sub_cancel, sub_self] at hsub
    calc z = c • (c⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
      _ ≤ c • (0 : X) := smul_le_smul_of_nonneg_left hle0 hc_pos.le
      _ = 0 := smul_zero c

omit [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X] in
private lemma inf_sum_of_disjoint_frag_irc {ι : Type*} {e : X} (he : 0 ≤ e) (s : Finset ι)
    (q : ι → X) (hq : ∀ j ∈ s, IsFragment (q j) e)
    (hdisj : ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ ≠ j₂ → Disjoint (q j₁) (q j₂)) {x : X} (hx : 0 ≤ x) :
    x ⊓ (∑ j ∈ s, q j) = ∑ j ∈ s, (x ⊓ q j) := by
  classical
  let _ : DistribLattice X := AddGroup.toDistribLattice X
  revert hq hdisj
  induction s using Finset.induction_on with
  | empty => intro _ _; simpa using inf_of_le_right hx
  | insert a s ha ih =>
    intro hq hdisj
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ q a := ((hq a (Finset.mem_insert_self a s)).nonneg_of_nonneg he).1
    have hs0 : 0 ≤ ∑ j ∈ s, q j := Finset.sum_nonneg fun j hj ↦
      ((hq j (Finset.mem_insert_of_mem hj)).nonneg_of_nonneg he).1
    have hda : Disjoint (q a) (∑ j ∈ s, q j) :=
      disjoint_sum_of_disjoint_irc s q fun j hj ↦ hdisj a (Finset.mem_insert_self a s) j
        (Finset.mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj ha).symm
    have hda_inf : Disjoint (x ⊓ q a) (∑ j ∈ s, (x ⊓ q j)) :=
      disjoint_sum_of_disjoint_irc s _ fun j hj ↦
        disjoint_of_abs_le_left
          (by rw [abs_of_nonneg (le_inf hx ha0), abs_of_nonneg ha0]; exact inf_le_right)
          (disjoint_of_abs_le_right
            (by rw [abs_of_nonneg
                  (le_inf hx (((hq j (Finset.mem_insert_of_mem hj)).nonneg_of_nonneg he).1)),
                abs_of_nonneg ((hq j (Finset.mem_insert_of_mem hj)).nonneg_of_nonneg he).1]
                exact inf_le_right)
            (hdisj a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
              (ne_of_mem_of_not_mem hj ha).symm))
    rw [add_eq_sup_of_disjoint_irc ha0 hs0 hda, inf_sup_left,
      ih (fun j hj ↦ hq j (Finset.mem_insert_of_mem hj))
        (fun j₁ hj₁ j₂ hj₂ hne ↦ hdisj j₁ (Finset.mem_insert_of_mem hj₁)
          j₂ (Finset.mem_insert_of_mem hj₂) hne),
      add_eq_sup_of_disjoint_irc (le_inf hx ha0)
        (Finset.sum_nonneg fun j hj ↦ le_inf hx
          ((hq j (Finset.mem_insert_of_mem hj)).nonneg_of_nonneg he).1) hda_inf]

/-- Simultaneous representation of `freudenthalStep e x m` and `freudenthalStep e y m` as
step functions over a common finite orthogonal partition of `e`. -/
theorem freudenthalStep_joint_step {e : X} (he : 0 ≤ e) (x y : X) (m : ℕ) :
    ∃ (N : ℕ) (a b : Fin N → ℝ) (u : Fin N → X),
      (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, IsFragment (u i) e) ∧
      (∀ i j, i ≠ j → Disjoint (u i) (u j)) ∧ (∑ i, u i = e) ∧
      freudenthalStep e x m = ∑ i, a i • u i ∧
      freudenthalStep e y m = ∑ i, b i • u i := by
  obtain ⟨k₁, c₁, p, hc₁, hp, hdisj_p, hsum_p, hstep_x⟩ := freudenthalStep_isStep he x m
  obtain ⟨k₂, c₂, q, hc₂, hq, hdisj_q, hsum_q, hstep_y⟩ := freudenthalStep_isStep he y m
  let equiv : Fin k₁ × Fin k₂ ≃ Fin (k₁ * k₂) := finProdFinEquiv
  refine ⟨k₁ * k₂, fun idx ↦ c₁ (equiv.symm idx).1, fun idx ↦ c₂ (equiv.symm idx).2,
    fun idx ↦ p (equiv.symm idx).1 ⊓ q (equiv.symm idx).2,
    fun _ ↦ hc₁ _, fun _ ↦ hc₂ _, fun _ ↦ (hp _).inf_mem he (hq _),
    fun idx₁ idx₂ hne ↦ ?_, ?_, ?_, ?_⟩
  · have hpair : equiv.symm idx₁ ≠ equiv.symm idx₂ := fun h ↦ hne (equiv.symm.injective h)
    have h0 : ∀ idx, 0 ≤ p (equiv.symm idx).1 ⊓ q (equiv.symm idx).2 :=
      fun idx ↦ (((hp _).inf_mem he (hq _)).nonneg_of_nonneg he).1
    by_cases h1 : (equiv.symm idx₁).1 = (equiv.symm idx₂).1
    · exact disjoint_of_le_of_nonneg_irc (h0 _) (h0 _) inf_le_right inf_le_right
        (hdisj_q _ _ fun h2 ↦ hpair (Prod.ext h1 h2))
    · exact disjoint_of_le_of_nonneg_irc (h0 _) (h0 _) inf_le_left inf_le_left (hdisj_p _ _ h1)
  · rw [← Fintype.sum_equiv equiv (fun z : Fin k₁ × Fin k₂ ↦ p z.1 ⊓ q z.2)
      (fun idx ↦ p (equiv.symm idx).1 ⊓ q (equiv.symm idx).2) (fun _ ↦ by simp),
      Fintype.sum_prod_type]
    have hinner : ∀ i : Fin k₁, ∑ j : Fin k₂, p i ⊓ q j = p i := fun i ↦ by
      rw [← inf_sum_of_disjoint_frag_irc he Finset.univ q (fun j _ ↦ hq j)
        (fun j₁ _ j₂ _ hj ↦ hdisj_q j₁ j₂ hj) ((hp i).nonneg_of_nonneg he).1, hsum_q,
        inf_of_le_left ((hp i).nonneg_of_nonneg he).2]
    simp_rw [hinner]; exact hsum_p
  · rw [hstep_x, ← Fintype.sum_equiv equiv
      (fun z : Fin k₁ × Fin k₂ ↦ c₁ z.1 • (p z.1 ⊓ q z.2))
      (fun idx ↦ c₁ (equiv.symm idx).1 • (p (equiv.symm idx).1 ⊓ q (equiv.symm idx).2))
      (fun _ ↦ by simp), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [← Finset.smul_sum, ← inf_sum_of_disjoint_frag_irc he Finset.univ q (fun j _ ↦ hq j)
      (fun j₁ _ j₂ _ hj ↦ hdisj_q j₁ j₂ hj) ((hp i).nonneg_of_nonneg he).1, hsum_q,
      inf_of_le_left ((hp i).nonneg_of_nonneg he).2]
  · rw [hstep_y, ← Fintype.sum_equiv equiv
      (fun z : Fin k₁ × Fin k₂ ↦ c₂ z.2 • (p z.1 ⊓ q z.2))
      (fun idx ↦ c₂ (equiv.symm idx).2 • (p (equiv.symm idx).1 ⊓ q (equiv.symm idx).2))
      (fun _ ↦ by simp), Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only; simp_rw [inf_comm (p _) (q j)]
    rw [← Finset.smul_sum, ← inf_sum_of_disjoint_frag_irc he Finset.univ p (fun i _ ↦ hp i)
      (fun i₁ _ i₂ _ hi ↦ hdisj_p i₁ i₂ hi) ((hq j).nonneg_of_nonneg he).1, hsum_p,
      inf_of_le_left ((hq j).nonneg_of_nonneg he).2]

/-- Positive homogeneity `idealRpow e (c • x) q = (c ^ q) • idealRpow e x q` for `0 ≤ c`,
`0 ≤ x ∈ principalOrderIdeal e`, and `0 < q`. -/
theorem idealRpow_smul {e x : X} (he : 0 ≤ e) {c : ℝ} (hc : 0 ≤ c) (hx0 : 0 ≤ x)
    (hxI : x ∈ principalOrderIdeal e) {q : ℝ} (hq : 0 < q) :
    idealRpow e (c • x) q = (c ^ q) • idealRpow e x q := by
  have h1 : idealRpow e (c • e) q = (c ^ q) • e := by
    have h := idealRpow_step_fn he (fun _ : Fin 1 ↦ c) (fun _ ↦ hc)
      (fun _ : Fin 1 ↦ e) (fun _ ↦ isFragment_self e)
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (by simp) hq
    simpa using h
  have hmul_c : c • x = idealPosMul e (c • e) x := by
    rw [idealPosMul_smul_left he hc he hx0 (mem_principalOrderIdeal_self e) hxI,
      idealPosMul_one_left he hx0 hxI]
  rw [hmul_c, idealRpow_mul he (smul_nonneg hc he) hx0
      ((principalOrderIdeal e).smul_mem c (mem_principalOrderIdeal_self e)) hxI hq, h1,
    idealPosMul_smul_left he (Real.rpow_nonneg hc q) he (idealRpow_nonneg he hx0 hxI hq)
      (mem_principalOrderIdeal_self e) (idealRpow_mem_principalOrderIdeal he hx0 hxI hq),
    idealPosMul_one_left he (idealRpow_nonneg he hx0 hxI hq)
      (idealRpow_mem_principalOrderIdeal he hx0 hxI hq)]

private lemma real_rpow_le_linear_add {q δ t : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hδ : 0 < δ) (ht : 0 ≤ t) :
    t ^ q ≤ δ ^ (q - 1) * t + δ ^ q := by
  rcases le_total t δ with htd | hdt
  · have h1 : t ^ q ≤ δ ^ q := Real.rpow_le_rpow ht htd hq0.le
    have h2 : 0 ≤ δ ^ (q - 1) * t := mul_nonneg (Real.rpow_nonneg hδ.le _) ht
    linarith
  · have ht_pos : 0 < t := hδ.trans_le hdt
    have h1 : t ^ (q - 1) ≤ δ ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos hδ hdt (sub_nonpos.mpr hq1)
    have h2 : t ^ q = t * t ^ (q - 1) := by
      simpa [Real.rpow_one] using Real.rpow_add ht_pos 1 (q - 1)
    have h3 : t * t ^ (q - 1) ≤ δ ^ (q - 1) * t := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 ht
    have h4 : 0 ≤ δ ^ q := Real.rpow_nonneg hδ.le q
    linarith

private lemma real_rpow_add_le_add_rpow_of_le_one {q a b : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ q ≤ a ^ q + b ^ q := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hq0.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow hq0.ne']
  set s := a + b
  have hs_pos : 0 < s := add_pos ha_pos hb_pos
  have has_le : a / s ≤ 1 := (div_le_one hs_pos).mpr (le_add_of_nonneg_right hb)
  have hbs_le : b / s ≤ 1 := (div_le_one hs_pos).mpr (le_add_of_nonneg_left ha)
  have h1 : a / s ≤ (a / s) ^ q := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hs_pos) has_le hq1
  have h2 : b / s ≤ (b / s) ^ q := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hs_pos) hbs_le hq1
  have hsum : 1 ≤ a ^ q / s ^ q + b ^ q / s ^ q := by
    rw [← Real.div_rpow ha hs_pos.le, ← Real.div_rpow hb hs_pos.le]
    have h12 : a / s + b / s = 1 := by
      rw [← add_div, div_self hs_pos.ne']
    linarith
  have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hs_pos.le q)
  rwa [one_mul, add_mul, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs_pos q).ne',
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs_pos q).ne'] at hmul

private lemma real_rpow_sub_le_linear_add_abs {q δ a b : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b ^ q - a ^ q ≤ δ ^ (q - 1) * |b - a| + δ ^ q := by
  rcases le_total b a with hba | hab
  · have h1 : b ^ q ≤ a ^ q := Real.rpow_le_rpow hb hba hq0.le
    have h2 : 0 ≤ δ ^ (q - 1) * |b - a| := mul_nonneg (Real.rpow_nonneg hδ.le _) (abs_nonneg _)
    have h3 : 0 ≤ δ ^ q := Real.rpow_nonneg hδ.le q
    linarith
  · have hsub : b ^ q ≤ a ^ q + (b - a) ^ q := by
      have hval := real_rpow_add_le_add_rpow_of_le_one hq0 hq1 ha (sub_nonneg.mpr hab)
      rwa [add_sub_cancel] at hval
    have h4 : (b - a) ^ q ≤ δ ^ (q - 1) * |b - a| + δ ^ q := by
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact real_rpow_le_linear_add hq0 hq1 hδ (sub_nonneg.mpr hab)
    linarith

/-- Sublinear Hölder-type increment bound for `0 < q ≤ 1` on `(principalOrderIdeal e)⁺`:
`idealRpow e y q - idealRpow e x q ≤ (δ ^ (q - 1)) • (y - x) + (δ ^ q) • e` for any `δ > 0`. -/
theorem idealRpow_sub_le_linear_of_le_one {e x y : X} (he : 0 ≤ e) (hx0 : 0 ≤ x)
    (hxy : x ≤ y) (hyI : y ∈ principalOrderIdeal e) {q δ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hδ : 0 < δ) :
    idealRpow e y q - idealRpow e x q ≤ (δ ^ (q - 1)) • (y - x) + (δ ^ q) • e := by
  let _ : IsArchimedeanLatticeGroup X :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete X›
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hxI : x ∈ principalOrderIdeal e :=
    (isOrderIdeal_principalOrderIdeal e).mem_of_nonneg_of_le hx0 hxy hyI
  obtain ⟨ry, _, hry⟩ := (mem_principalOrderIdeal_iff_of_nonneg he).mp hyI
  rw [abs_of_nonneg hy0] at hry
  obtain ⟨M, hM⟩ := exists_nat_ge ry
  have hyM : y ≤ M • e := hry.trans <| by
    rw [← Nat.cast_smul_eq_nsmul ℝ M e]; exact smul_le_smul_of_nonneg_right hM he
  have hxM : x ≤ M • e := hxy.trans hyM
  refine IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul he fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨m1, _, _, hup_y⟩ := idealRpow_freudenthalStep_error he hy0 hyI hq0 hε2
  obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one
    (div_pos hε2 (by positivity : (0 : ℝ) < δ ^ (q - 1) + 1)) (by norm_num : (2 : ℝ)⁻¹ < 1)
  set m := max (max m1 M) k0
  have hMm : M ≤ m := (le_max_right m1 M).trans (le_max_left _ k0)
  have hpow_lt : (2 : ℝ)⁻¹ ^ m < ε / 2 / (δ ^ (q - 1) + 1) :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right _ k0)).trans_lt hk0
  have hym0 := freudenthalStep_nonneg he y m
  have hxm0 := freudenthalStep_nonneg he x m
  have hy_err : idealRpow e y q ≤ idealRpow e (freudenthalStep e y m) q + (ε / 2) • e :=
    hup_y.trans (add_le_add (idealRpow_mono he (freudenthalStep_nonneg he y m1)
      (freudenthalStep_mono he y ((le_max_left m1 M).trans (le_max_left _ k0)))
      (freudenthalStep_mem_principalOrderIdeal he y m) hq0) le_rfl)
  obtain ⟨N, a, b, p, ha0, hb0, hp, hdisj, hsum, hstep_x, hstep_y⟩ :=
    freudenthalStep_joint_step he x y m
  have hp0 : ∀ i, 0 ≤ p i := fun i ↦ ((hp i).nonneg_of_nonneg he).1
  have habs_step : |freudenthalStep e y m - freudenthalStep e x m| =
      ∑ i, |b i - a i| • p i := by
    have hdiff_eq : freudenthalStep e y m - freudenthalStep e x m = ∑ i, (b i - a i) • p i := by
      rw [hstep_y, hstep_x, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
    rw [hdiff_eq]
    have hfin : ∀ s : Finset (Fin N),
        |∑ i ∈ s, (b i - a i) • p i| = ∑ i ∈ s, |b i - a i| • p i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi,
          abs_add_eq_of_disjoint (disjoint_sum_of_disjoint_irc s _ fun j hj ↦
            disjoint_smul_left _ (disjoint_smul_right _ (hdisj i j fun h ↦ hi (h ▸ hj)))),
          ih, abs_smul, abs_of_nonneg (hp0 i)]
    exact hfin Finset.univ
  have hstep_bound : idealRpow e (freudenthalStep e y m) q - idealRpow e (freudenthalStep e x m) q ≤
      (δ ^ (q - 1)) • |freudenthalStep e y m - freudenthalStep e x m| + (δ ^ q) • e := by
    rw [habs_step, hstep_y, hstep_x,
      idealRpow_step_fn he b hb0 p hp hdisj hsum hq0,
      idealRpow_step_fn he a ha0 p hp hdisj hsum hq0,
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    conv_rhs => arg 2; rw [← hsum, Finset.smul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sub_smul, smul_smul, ← add_smul]
    exact smul_le_smul_of_nonneg_right
      (real_rpow_sub_le_linear_add_abs hq0 hq1 hδ (ha0 i) (hb0 i)) (hp0 i)
  have hx_up : x ≤ freudenthalStep e x m + ((2 : ℝ)⁻¹ ^ m) • e := by
    have habs := abs_sub_freudenthalStep_le he hx0 hxM hMm
    rwa [abs_of_nonneg (sub_nonneg.mpr (freudenthalStep_le he hx0 m)), sub_le_iff_le_add'] at habs
  have hstep_xy : freudenthalStep e x m ≤ freudenthalStep e y m := by
    rw [freudenthalStep_def, freudenthalStep_def]
    refine Finset.sum_le_sum fun k _ ↦ smul_le_smul_of_nonneg_left ?_ (by positivity)
    refine (isLUB_inf_nsmul_compOf he (posPart_nonneg _)).2 ?_
    rintro _ ⟨n, rfl⟩
    exact (inf_le_inf_left e (nsmul_le_nsmul_right
      (posPart_mono (sub_le_sub_right hxy _)) n)).trans
      ((isLUB_inf_nsmul_compOf he (posPart_nonneg _)).1 ⟨n, rfl⟩)
  have habs_diff_le : |freudenthalStep e y m - freudenthalStep e x m| ≤
      (y - x) + ((2 : ℝ)⁻¹ ^ m) • e := by
    rw [abs_of_nonneg (sub_nonneg.mpr hstep_xy)]
    have h1 : freudenthalStep e y m ≤ y := freudenthalStep_le he hy0 m
    have h2 : y - (freudenthalStep e x m + ((2 : ℝ)⁻¹ ^ m) • e) ≤ y - x :=
      sub_le_sub_left hx_up y
    have h3 : freudenthalStep e y m - freudenthalStep e x m ≤
        (y - (freudenthalStep e x m + ((2 : ℝ)⁻¹ ^ m) • e)) + ((2 : ℝ)⁻¹ ^ m) • e := by
      have h_id : (y - (freudenthalStep e x m + ((2 : ℝ)⁻¹ ^ m) • e)) + ((2 : ℝ)⁻¹ ^ m) • e =
          y - freudenthalStep e x m := by abel
      rw [h_id]; exact sub_le_sub_right h1 _
    exact h3.trans (add_le_add_left h2 _)
  have hcoeff_lt : (δ ^ (q - 1)) * ((2 : ℝ)⁻¹ ^ m) + ε / 2 ≤ ε := by
    have h1 : (δ ^ (q - 1)) * ((2 : ℝ)⁻¹ ^ m) ≤ (δ ^ (q - 1) + 1) * ((2 : ℝ)⁻¹ ^ m) := by
      have hpow0 : 0 ≤ (2 : ℝ)⁻¹ ^ m := by positivity
      linarith
    have hden_pos : 0 < δ ^ (q - 1) + 1 := by positivity
    have h2 : (δ ^ (q - 1) + 1) * ((2 : ℝ)⁻¹ ^ m) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left hpow_lt.le hden_pos.le).trans (mul_div_cancel₀ _ hden_pos.ne').le
    linarith
  have hx_step_mono : idealRpow e (freudenthalStep e x m) q ≤ idealRpow e x q :=
    idealRpow_mono he hxm0 (freudenthalStep_le he hx0 m) hxI hq0
  calc idealRpow e y q - idealRpow e x q
      ≤ (idealRpow e (freudenthalStep e y m) q + (ε / 2) • e) -
          idealRpow e (freudenthalStep e x m) q := sub_le_sub hy_err hx_step_mono
    _ = (idealRpow e (freudenthalStep e y m) q - idealRpow e (freudenthalStep e x m) q) +
          (ε / 2) • e := by abel
    _ ≤ ((δ ^ (q - 1)) • |freudenthalStep e y m - freudenthalStep e x m| + (δ ^ q) • e) +
          (ε / 2) • e := add_le_add hstep_bound le_rfl
    _ ≤ ((δ ^ (q - 1)) • ((y - x) + ((2 : ℝ)⁻¹ ^ m) • e) + (δ ^ q) • e) + (ε / 2) • e :=
        add_le_add (add_le_add
          (smul_le_smul_of_nonneg_left habs_diff_le (Real.rpow_nonneg hδ.le _)) le_rfl) le_rfl
    _ = ((δ ^ (q - 1)) • (y - x) + (δ ^ q) • e) +
          ((δ ^ (q - 1)) * ((2 : ℝ)⁻¹ ^ m) + ε / 2) • e := by
        rw [smul_add, smul_smul, add_smul]; abel
    _ ≤ ((δ ^ (q - 1)) • (y - x) + (δ ^ q) • e) + ε • e := by
        refine add_le_add le_rfl (smul_le_smul_of_nonneg_right ?_ he)
        linarith

/-- Order continuity from below of `idealRpow e · q` (`q > 0`) on `(principalOrderIdeal e)⁺`. -/
theorem idealRpow_orderContinuous_below {e a : X} (he : 0 ≤ e) (ha0 : 0 ≤ a)
    (haI : a ∈ principalOrderIdeal e) {q : ℝ} (hq : 0 < q) {ι : Type*} [Nonempty ι] {x : ι → X}
    (hx0 : ∀ i, 0 ≤ x i) (hlub : IsLUB (Set.range x) a) :
    IsLUB (Set.range fun i ↦ idealRpow e (x i) q) (idealRpow e a q) := by
  let _ : IsArchimedeanLatticeGroup X :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete X›
  have hx_le : ∀ i, x i ≤ a := fun i ↦ hlub.1 ⟨i, rfl⟩
  have hxI : ∀ i, x i ∈ principalOrderIdeal e := fun i ↦
    (isOrderIdeal_principalOrderIdeal e).mem_of_nonneg_of_le (hx0 i) (hx_le i) haI
  refine ⟨by rintro _ ⟨i, rfl⟩; exact idealRpow_mono he (hx0 i) (hx_le i) haI hq, fun w hw ↦ ?_⟩
  have hw_ge : ∀ i, idealRpow e (x i) q ≤ w := fun i ↦ hw ⟨i, rfl⟩
  obtain ⟨ra, _, hra⟩ := (mem_principalOrderIdeal_iff_of_nonneg he).mp haI
  rw [abs_of_nonneg ha0] at hra
  obtain ⟨M, hM⟩ := exists_nat_ge ra
  have haM : a ≤ (M : ℝ) • e := hra.trans (smul_le_smul_of_nonneg_right hM he)
  rcases lt_trichotomy q 1 with hq_lt | rfl | hq_gt
  · refine IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul he fun ε hε ↦ ?_
    set δ : ℝ := (ε / 2) ^ (1 / q)
    have hδ : 0 < δ := Real.rpow_pos_of_pos (half_pos hε) _
    have hδq : δ ^ q = ε / 2 := by
      dsimp only [δ]
      rw [← Real.rpow_mul (half_pos hε).le, one_div_mul_cancel hq.ne', Real.rpow_one]
    have hglb := isGLB_smul_sub_of_isLUB_irc hlub (Real.rpow_nonneg hδ.le (q - 1))
    have hlb : idealRpow e a q - w - (δ ^ q) • e ∈
        lowerBounds (Set.range fun i ↦ (δ ^ (q - 1)) • (a - x i)) := by
      rintro _ ⟨i, rfl⟩; dsimp only
      have h1 := idealRpow_sub_le_linear_of_le_one he (hx0 i) (hx_le i) haI hq hq_lt.le hδ
      exact (sub_le_sub_right (sub_le_sub_left (hw_ge i) _) _).trans (sub_le_iff_le_add.mpr h1)
    have hle0 : idealRpow e a q - w - (δ ^ q) • e ≤ 0 := hglb.2 hlb
    have hle1 : idealRpow e a q ≤ w + (ε / 2) • e := by
      rw [hδq] at hle0
      exact sub_le_iff_le_add'.mp ((sub_le_iff_le_add.mp hle0).trans_eq (zero_add _))
    exact hle1.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_right (by linarith) he))
  · have hglb := isGLB_smul_sub_of_isLUB_irc hlub zero_le_one
    have hlb : idealRpow e a 1 - w ∈ lowerBounds (Set.range fun i ↦ (1 : ℝ) • (a - x i)) := by
      rintro _ ⟨i, rfl⟩; dsimp only
      have hw_i := hw_ge i
      rw [idealRpow_one he (hx0 i) (hxI i)] at hw_i
      rw [idealRpow_one he ha0 haI, one_smul]
      exact sub_le_sub_left hw_i a
    exact sub_nonpos.mp (hglb.2 hlb)
  · set C : ℝ := q * ((M : ℝ) ^ (q - 1))
    have hglb := isGLB_smul_sub_of_isLUB_irc hlub (by positivity : 0 ≤ C)
    have hlb : idealRpow e a q - w ∈ lowerBounds (Set.range fun i ↦ C • (a - x i)) := by
      rintro _ ⟨i, rfl⟩; dsimp only
      have hconv := mul_sub_le_idealRpow he (hx0 i) ha0 (hxI i) haI hq_gt
      have hqm1 : 0 < q - 1 := sub_pos.mpr hq_gt
      have ha_rpow_le : idealRpow e a (q - 1) ≤ ((M : ℝ) ^ (q - 1)) • e :=
        (idealRpow_mono he ha0 haM
          ((principalOrderIdeal e).smul_mem _ (mem_principalOrderIdeal_self e)) hqm1).trans_eq
          (by rw [idealRpow_smul he (Nat.cast_nonneg M) he (mem_principalOrderIdeal_self e) hqm1,
            idealRpow_one_unit he hqm1])
      have hsub_prod : idealRpow e a q - idealPosMul e (idealRpow e a (q - 1)) (x i) =
          idealPosMul e (idealRpow e a (q - 1)) (a - x i) := by
        have hsum := idealPosMul_add_right he (idealRpow_nonneg he ha0 haI hqm1)
          (hx0 i) (sub_nonneg.mpr (hx_le i)) (idealRpow_mem_principalOrderIdeal he ha0 haI hqm1)
          (hxI i) ((principalOrderIdeal e).sub_mem haI (hxI i))
        rw [add_sub_cancel, idealPosMul_comm he (idealRpow_nonneg he ha0 haI hqm1) ha0
            (idealRpow_mem_principalOrderIdeal he ha0 haI hqm1) haI] at hsum
        conv_lhs at hsum => arg 2; rw [← idealRpow_one he ha0 haI]
        rw [idealRpow_add_rpow he ha0 haI zero_lt_one hqm1, add_sub_cancel 1 q] at hsum
        exact (eq_sub_of_add_eq' hsum.symm).symm
      have h1 : idealRpow e a q - idealRpow e (x i) q ≤
          q • idealPosMul e (idealRpow e a (q - 1)) (a - x i) := by
        have hq_expand : q • idealRpow e a q =
            idealRpow e a q + (q - 1) • idealRpow e a q := by
          have h1' : (1 + (q - 1)) • idealRpow e a q =
              idealRpow e a q + (q - 1) • idealRpow e a q := by rw [add_smul, one_smul]
          rwa [add_sub_cancel] at h1'
        rw [← hsub_prod, smul_sub, sub_le_sub_iff, hq_expand]
        calc idealRpow e a q + q • idealPosMul e (idealRpow e a (q - 1)) (x i)
            ≤ idealRpow e a q + (idealRpow e (x i) q + (q - 1) • idealRpow e a q) :=
              add_le_add_right hconv _
          _ = (idealRpow e a q + (q - 1) • idealRpow e a q) + idealRpow e (x i) q := by ac_rfl
      have h2 : idealPosMul e (idealRpow e a (q - 1)) (a - x i) ≤
          ((M : ℝ) ^ (q - 1)) • (a - x i) :=
        (idealPosMul_mono_left he (idealRpow_mem_principalOrderIdeal he ha0 haI hqm1)
          ((principalOrderIdeal e).smul_mem _ (mem_principalOrderIdeal_self e)) ha_rpow_le
          (sub_nonneg.mpr (hx_le i))).trans_eq (by
                        rw [idealPosMul_smul_left he (Real.rpow_nonneg (Nat.cast_nonneg M) _) he
                (sub_nonneg.mpr (hx_le i)) (mem_principalOrderIdeal_self e)
                ((principalOrderIdeal e).sub_mem haI (hxI i)),
              idealPosMul_one_left he (sub_nonneg.mpr (hx_le i))
                ((principalOrderIdeal e).sub_mem haI (hxI i))])
      calc idealRpow e a q - w
          ≤ idealRpow e a q - idealRpow e (x i) q := sub_le_sub_left (hw_ge i) _
        _ ≤ q • idealPosMul e (idealRpow e a (q - 1)) (a - x i) := h1
        _ ≤ q • (((M : ℝ) ^ (q - 1)) • (a - x i)) := smul_le_smul_of_nonneg_left h2 hq.le
        _ = C • (a - x i) := by dsimp only [C]; rw [smul_smul]
    exact sub_nonpos.mp (hglb.2 hlb)

end IdealRpowContinuity

end VectorLattice

module

public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm

/-!
# Subgroup-Indexed Gowers Box Norms, Subgroup Monotonicity, and Product-Group Fibers

Finite-group subgroup-indexed Gowers box norms for `PaperLib.Dynamics.NilfactorGowers`:
generalization of `AddCommGroup.gowersBoxDiag` and `AddCommGroup.gowersNorm` from full-group shifts
to arbitrary tuples of subgroups `H : Fin d → AddSubgroup G`, codimension-$1$ norm-squared slice
factorizations, inductive multiplicative-derivative recursion, degree-$1$ and degree-$2$ formulas,
coordinate permutation invariance, full-group and trivial-subgroup identifications, subgroup
monotonicity, product-group directional fiber identities, and concrete separation witnesses on
`ZMod 3 × ZMod 3`.

## Main declarations
* `AddCommGroup.subgroupBoxDiag`, `AddCommGroup.subgroupBoxNorm`,
  `AddCommGroup.subgroupBoxDiag_def`, `AddCommGroup.subgroupBoxDiag_eq`,
  `AddCommGroup.subgroupBoxNorm_def`.
* `AddCommGroup.subgroupBoxDiag_succ_eq_expect_norm_sq`,
  `AddCommGroup.subgroupBoxDiag_im_eq_zero`, `AddCommGroup.subgroupBoxDiag_re_nonneg`,
  `AddCommGroup.ofReal_subgroupBoxDiag_re`, `AddCommGroup.subgroupBoxNorm_nonneg`,
  `AddCommGroup.subgroupBoxNorm_pow_two_pow`,
  `AddCommGroup.subgroupBoxDiag_succ_eq_expect_mulDeriv`,
  `AddCommGroup.subgroupBoxDiag_one_eq_expect_norm_sq`,
  `AddCommGroup.subgroupBoxNorm_one_sq`,
  `AddCommGroup.subgroupBoxDiag_two_eq_expect_mulDeriv`,
  `AddCommGroup.subgroupBoxNorm_two_pow_four_eq_expect`.
* `AddCommGroup.subgroupBoxDiag_top`, `AddCommGroup.subgroupBoxNorm_top`,
  `AddCommGroup.subgroupBoxDiag_bot`, `AddCommGroup.subgroupBoxNorm_bot`,
  `AddCommGroup.subgroupBoxNorm_le_expect_norm_pow`,
  `AddCommGroup.subgroupBoxNorm_le_one_of_norm_le_one`,
  `AddCommGroup.subgroupBoxNorm_zero`, `AddCommGroup.subgroupBoxNorm_smul`,
  `AddCommGroup.subgroupBoxNorm_conj`, `AddCommGroup.subgroupBoxNorm_translate`,
  `AddCommGroup.subgroupBoxNorm_one_const`, `AddCommGroup.subgroupBoxDiag_reindex`,
  `AddCommGroup.subgroupBoxNorm_reindex`.
* `AddCommGroup.expect_mulDeriv_subgroup_eq_expect_norm_sq`,
  `AddCommGroup.expect_norm_sq_expect_subgroup_le_of_le`,
  `AddCommGroup.subgroupBoxDiag_re_le_of_le`, `AddCommGroup.subgroupBoxNorm_le_of_le`,
  `AddCommGroup.gowersNorm_le_subgroupBoxNorm`,
  `AddCommGroup.subgroupBoxDiag_prod_bot_top`, `AddCommGroup.subgroupBoxDiag_prod_top_bot`,
  `AddCommGroup.subgroupBoxNorm_prod_bot_top_pow`,
  `AddCommGroup.subgroupBoxNorm_prod_top_bot_pow`,
  `AddCommGroup.subgroupBoxNorm_range_inr_pow`,
  `AddCommGroup.subgroupBoxNorm_range_inl_pow`.
* `ZMod.exists_subgroupBoxNorm_quadGauss_separation_zmod_three`,
  `ZMod.exists_subgroupBoxNorm_bilinear_separation_zmod_three`.

## References

* Zi Li Lim, *Uniform nonlinear Szemer\'{e}di theorem for corners in finite fields*,
  arXiv:2501.04887 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators

namespace AddCommGroup
/-! ### Definitions and Basic Unfolding API -/
section Definitions
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Subgroup-indexed degree-$d$ Gowers box evaluation $\Lambda_{\square(H)}(f)$ along a family
of subgroups $H : \mathrm{Fin}\,d \to \mathrm{AddSubgroup}\,G$. -/
@[expose]
noncomputable def subgroupBoxDiag {d : ℕ} (H : Fin d → AddSubgroup G) (f : G → ℂ) : ℂ :=
  let _ : Fintype (∀ i : Fin d, H i) := Fintype.ofFinite _
  𝔼 x : G, 𝔼 h : (∀ i : Fin d, H i),
    ∏ ω : (Fin d → Bool), parityConj (cubeWeight ω) (f (x + cubeShift ω (fun i ↦ (h i : G))))

/-- Definitional unfolding of `AddCommGroup.subgroupBoxDiag`. -/
lemma subgroupBoxDiag_def {d : ℕ} (H : Fin d → AddSubgroup G) (f : G → ℂ) :
    subgroupBoxDiag H f =
      let _ : Fintype (∀ i : Fin d, H i) := Fintype.ofFinite _
      𝔼 x : G, 𝔼 h : (∀ i : Fin d, H i),
        ∏ ω : (Fin d → Bool),
          parityConj (cubeWeight ω) (f (x + cubeShift ω (fun i ↦ (h i : G)))) := rfl

private lemma expect_fintype_congr {α M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (ft₁ ft₂ : Fintype α) (g : α → M) :
    @Finset.expect α M _ _ (@Finset.univ α ft₁) g =
      @Finset.expect α M _ _ (@Finset.univ α ft₂) g := by
  have h := Subsingleton.elim ft₁ ft₂
  subst h
  rfl

/-- Unfolding of `AddCommGroup.subgroupBoxDiag` for an arbitrary `Fintype` instance on the
subgroup tuple. -/
lemma subgroupBoxDiag_eq {d : ℕ} (H : Fin d → AddSubgroup G) [Fintype (∀ i : Fin d, H i)]
    (f : G → ℂ) :
    subgroupBoxDiag H f = 𝔼 x : G, 𝔼 h : (∀ i : Fin d, H i),
      ∏ ω : (Fin d → Bool),
        parityConj (cubeWeight ω) (f (x + cubeShift ω (fun i ↦ (h i : G)))) := by
  rw [subgroupBoxDiag_def]
  refine Finset.expect_congr rfl fun _ _ ↦ ?_
  exact expect_fintype_congr _ _ _

/-- Subgroup-indexed Gowers box norm
$\|f\|_{\square(H)} = (\mathrm{Re}\,\Lambda_{\square(H)}(f))^{1/2^d}$. -/
@[expose]
noncomputable def subgroupBoxNorm {d : ℕ} (H : Fin d → AddSubgroup G) (f : G → ℂ) : ℝ :=
  (subgroupBoxDiag H f).re ^ ((1 : ℝ) / (2 ^ d : ℝ))

/-- Definitional unfolding of `AddCommGroup.subgroupBoxNorm`. -/
lemma subgroupBoxNorm_def {d : ℕ} (H : Fin d → AddSubgroup G) (f : G → ℂ) :
    subgroupBoxNorm H f = (subgroupBoxDiag H f).re ^ ((1 : ℝ) / (2 ^ d : ℝ)) := rfl
end Definitions

/-! ### Private Cube Helpers, Recursive Slicing, Reality, and Nonnegativity -/
section SlicingPositivity
private def boolSnocEquiv (d : ℕ) : ((Fin d → Bool) × Bool) ≃ (Fin (d + 1) → Bool) :=
  ⟨fun p ↦ Fin.snoc p.1 p.2, fun ω ↦ (Fin.init ω, ω (Fin.last d)),
    fun p ↦ by ext <;> simp [Fin.init], Fin.snoc_init_self⟩

private lemma prod_boolCube_succ {d : ℕ} {M : Type*} [CommMonoid M]
    (F : (Fin (d + 1) → Bool) → M) :
    (∏ ω : (Fin (d + 1) → Bool), F ω) =
      (∏ ω' : (Fin d → Bool), F (Fin.snoc ω' false)) *
        (∏ ω' : (Fin d → Bool), F (Fin.snoc ω' true)) := by
  rw [← Fintype.prod_equiv (boolSnocEquiv d) (fun p ↦ F (Fin.snoc p.1 p.2)) F (fun _ ↦ rfl),
    Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [Fintype.prod_bool, mul_comm]

private def subgroupSnocEquiv {d : ℕ} {G : Type*} [AddCommGroup G]
    (H : Fin (d + 1) → AddSubgroup G) :
    (H (Fin.last d) × (∀ i : Fin d, Fin.init H i)) ≃ (∀ i : Fin (d + 1), H i) where
  toFun p := Fin.snoc (α := fun j ↦ ↥(H j)) p.2 p.1
  invFun h := (h (Fin.last d), Fin.init h)
  left_inv p := Prod.ext
    (Fin.snoc_last (α := fun j ↦ ↥(H j)) (p := p.2) (x := p.1))
    (Fin.init_snoc (α := fun j ↦ ↥(H j)) (p := p.2) (x := p.1))
  right_inv h := Fin.snoc_init_self h

private lemma cubeShift_snoc_sub {d : ℕ} {G : Type*} [AddCommGroup G]
    (H : Fin (d + 1) → AddSubgroup G) (t : H (Fin.last d)) (h' : ∀ i : Fin d, Fin.init H i)
    (ω' : Fin d → Bool) :
    cubeShift (Fin.snoc ω' false) (fun i ↦ ((subgroupSnocEquiv H (t, h') i) : G)) =
      cubeShift ω' (fun i ↦ (h' i : G)) ∧
    cubeShift (Fin.snoc ω' true) (fun i ↦ ((subgroupSnocEquiv H (t, h') i) : G)) =
      cubeShift ω' (fun i ↦ (h' i : G)) + (t : G) := by
  have hinit : Fin.init (fun i ↦ ((subgroupSnocEquiv H (t, h') i) : G)) =
      fun i ↦ (h' i : G) := by
    ext i
    exact congrArg Subtype.val (Fin.snoc_castSucc (α := fun j ↦ ↥(H j)) (p := h') (x := t) (i := i))
  constructor
  · rw [cubeShift_snoc_false, hinit]
  · rw [cubeShift_snoc_true, hinit]
    exact congrArg (cubeShift ω' (fun i ↦ (h' i : G)) + ·)
      (congrArg Subtype.val (Fin.snoc_last (α := fun j ↦ ↥(H j)) (p := h') (x := t)))

private lemma expect_subgroup_snoc {d : ℕ} {G M : Type*} [AddCommGroup G] [AddCommMonoid M]
    [Module ℚ≥0 M] (H : Fin (d + 1) → AddSubgroup G) [Fintype (∀ i : Fin (d + 1), H i)]
    [Fintype (H (Fin.last d))] [Fintype (∀ i : Fin d, Fin.init H i)]
    (F : (∀ i : Fin (d + 1), H i) → M) :
    (𝔼 h : (∀ i : Fin (d + 1), H i), F h) =
      𝔼 t : H (Fin.last d), 𝔼 h' : (∀ i : Fin d, Fin.init H i),
        F (subgroupSnocEquiv H (t, h')) := by
  rw [← Fintype.expect_equiv (subgroupSnocEquiv H)
    (fun p ↦ F (subgroupSnocEquiv H p)) F (fun _ ↦ rfl),
    ← Finset.univ_product_univ, Finset.expect_product]

private lemma norm_expect_finset_le {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    ‖𝔼 i ∈ s, g i‖ ≤ 𝔼 i ∈ s, ‖g i‖ := by
  simp only [Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le s g) (Nat.cast_nonneg _)

variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma subgroupBoxDiag_zero_dim (H : Fin 0 → AddSubgroup G) (f : G → ℂ) :
    subgroupBoxDiag H f = 𝔼 x : G, f x := by
  classical
  rw [subgroupBoxDiag_eq]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [Finset.univ_unique, Finset.expect_singleton, Fintype.prod_unique, cubeWeight_zero,
    parityConj_zero, cubeShift_zero, add_zero]

/-- **Codimension-$1$ norm-squared slice factorization** of `AddCommGroup.subgroupBoxDiag` at
degree $d + 1$. -/
theorem subgroupBoxDiag_succ_eq_expect_norm_sq {d : ℕ} (H : Fin (d + 1) → AddSubgroup G)
    [Fintype (∀ i : Fin d, Fin.init H i)] [Fintype (H (Fin.last d))] (f : G → ℂ) :
    subgroupBoxDiag H f = 𝔼 h' : (∀ i : Fin d, Fin.init H i), 𝔼 x : G,
      ((‖𝔼 s : H (Fin.last d), ∏ ω' : (Fin d → Bool),
        parityConj (cubeWeight ω')
          (f (x + (s : G) + cubeShift ω' (fun i ↦ (h' i : G))))‖ ^ 2 : ℝ) : ℂ) := by
  classical
  rw [subgroupBoxDiag_eq, expect_comm]
  have hsplit : (𝔼 h : (∀ i : Fin (d + 1), H i), 𝔼 x : G, ∏ ω : (Fin (d + 1) → Bool),
      parityConj (cubeWeight ω) (f (x + cubeShift ω (fun i ↦ (h i : G))))) =
      𝔼 h' : (∀ i : Fin d, Fin.init H i), 𝔼 x : G, 𝔼 t : H (Fin.last d),
        (∏ ω' : (Fin d → Bool), parityConj (cubeWeight ω')
          (f (x + cubeShift ω' (fun i ↦ (h' i : G))))) *
        starRingEnd ℂ (∏ ω' : (Fin d → Bool), parityConj (cubeWeight ω')
          (f (x + (t : G) + cubeShift ω' (fun i ↦ (h' i : G))))) := by
    rw [expect_subgroup_snoc, expect_comm]
    refine Finset.expect_congr rfl fun h' _ ↦ ?_
    rw [expect_comm]
    refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun t _ ↦ ?_
    rw [prod_boolCube_succ, map_prod]
    congr 1
    · refine Finset.prod_congr rfl fun ω' _ ↦ ?_
      rw [cubeWeight_snoc_false, (cubeShift_snoc_sub H t h' ω').1]
    · refine Finset.prod_congr rfl fun ω' _ ↦ ?_
      rw [cubeWeight_snoc_true, add_comm (cubeWeight ω') 1, parityConj_add, parityConj_one,
        (cubeShift_snoc_sub H t h' ω').2, add_comm (cubeShift ω' _) (t : G), ← add_assoc]
  rw [hsplit]
  refine Finset.expect_congr rfl fun h' _ ↦ ?_
  let Φ : G → ℂ := fun y ↦ ∏ ω' : (Fin d → Bool),
    parityConj (cubeWeight ω') (f (y + cubeShift ω' (fun i ↦ (h' i : G))))
  have hshift (s : H (Fin.last d)) :
      (𝔼 x : G, 𝔼 t : H (Fin.last d), Φ x * starRingEnd ℂ (Φ (x + (t : G)))) =
        𝔼 x : G, 𝔼 t : H (Fin.last d), Φ (x + (s : G)) *
          starRingEnd ℂ (Φ (x + ((s + t : H (Fin.last d)) : G))) := by
    refine (Fintype.expect_equiv (Equiv.addRight (s : G))
      (fun x ↦ 𝔼 t : H (Fin.last d), Φ (x + (s : G)) *
        starRingEnd ℂ (Φ (x + ((s + t : H (Fin.last d)) : G))))
      (fun y ↦ 𝔼 t : H (Fin.last d), Φ y * starRingEnd ℂ (Φ (y + (t : G))))
      fun x ↦ Finset.expect_congr rfl fun t _ ↦ ?_).symm
    simp only [Equiv.coe_addRight, AddSubgroup.coe_add, add_assoc]
  have havg : (𝔼 x : G, 𝔼 t : H (Fin.last d), Φ x * starRingEnd ℂ (Φ (x + (t : G)))) =
      𝔼 s : H (Fin.last d), 𝔼 x : G, 𝔼 t : H (Fin.last d),
        Φ (x + (s : G)) * starRingEnd ℂ (Φ (x + ((s + t : H (Fin.last d)) : G))) := by
    rw [← Fintype.expect_const (ι := H (Fin.last d))
      (𝔼 x : G, 𝔼 t : H (Fin.last d), Φ x * starRingEnd ℂ (Φ (x + (t : G))))]
    exact Finset.expect_congr rfl fun s _ ↦ hshift s
  rw [havg, expect_comm]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  have hsub (s : H (Fin.last d)) :
      (𝔼 t : H (Fin.last d), starRingEnd ℂ (Φ (x + ((s + t : H (Fin.last d)) : G)))) =
        starRingEnd ℂ (𝔼 u : H (Fin.last d), Φ (x + (u : G))) := by
    rw [map_expect]
    exact Fintype.expect_equiv (Equiv.addLeft s) _ _ fun _ ↦ rfl
  simp_rw [← Finset.mul_expect, hsub]
  rw [← Finset.expect_mul, Complex.mul_conj', Complex.ofReal_pow]

/-- For every degree $d \ge 1$, $\mathrm{Im}\,\Lambda_{\square(H)}(f) = 0$. -/
theorem subgroupBoxDiag_im_eq_zero {d : ℕ} (hd : 1 ≤ d) (H : Fin d → AddSubgroup G)
    (f : G → ℂ) : (subgroupBoxDiag H f).im = 0 := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [subgroupBoxDiag_succ_eq_expect_norm_sq]
  simp_rw [← Complex.ofReal_expect]
  rw [Complex.ofReal_im]

private lemma subgroupBoxDiag_succ_re {d : ℕ} (H : Fin (d + 1) → AddSubgroup G)
    [Fintype (∀ i : Fin d, Fin.init H i)] [Fintype (H (Fin.last d))] (f : G → ℂ) :
    (subgroupBoxDiag H f).re = 𝔼 h' : (∀ i : Fin d, Fin.init H i), 𝔼 x : G,
      ‖𝔼 s : H (Fin.last d), ∏ ω' : (Fin d → Bool),
        parityConj (cubeWeight ω')
          (f (x + (s : G) + cubeShift ω' (fun i ↦ (h' i : G))))‖ ^ 2 := by
  rw [subgroupBoxDiag_succ_eq_expect_norm_sq]
  simp_rw [← Complex.ofReal_expect]
  rw [Complex.ofReal_re]

/-- For every degree $d \ge 1$, $\mathrm{Re}\,\Lambda_{\square(H)}(f) \ge 0$. -/
theorem subgroupBoxDiag_re_nonneg {d : ℕ} (hd : 1 ≤ d) (H : Fin d → AddSubgroup G)
    (f : G → ℂ) : 0 ≤ (subgroupBoxDiag H f).re := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [subgroupBoxDiag_succ_re]
  exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _

/-- Real-to-complex coercion of $\mathrm{Re}\,\Lambda_{\square(H)}(f)$ for $d \ge 1$. -/
theorem ofReal_subgroupBoxDiag_re {d : ℕ} (hd : 1 ≤ d) (H : Fin d → AddSubgroup G)
    (f : G → ℂ) : ((subgroupBoxDiag H f).re : ℂ) = subgroupBoxDiag H f :=
  Complex.ext (by simp) (by rw [Complex.ofReal_im, subgroupBoxDiag_im_eq_zero hd])

/-- Nonnegativity $\|f\|_{\square(H)} \ge 0$ for every $d \ge 1$. -/
theorem subgroupBoxNorm_nonneg {d : ℕ} (hd : 1 ≤ d) (H : Fin d → AddSubgroup G)
    (f : G → ℂ) : 0 ≤ subgroupBoxNorm H f :=
  Real.rpow_nonneg (subgroupBoxDiag_re_nonneg hd H f) _

/-- $2^d$-th power of $\|f\|_{\square(H)}$ equals $\mathrm{Re}\,\Lambda_{\square(H)}(f)$
for $d \ge 1$. -/
theorem subgroupBoxNorm_pow_two_pow {d : ℕ} (hd : 1 ≤ d) (H : Fin d → AddSubgroup G)
    (f : G → ℂ) : (subgroupBoxNorm H f) ^ (2 ^ d) = (subgroupBoxDiag H f).re := by
  rw [subgroupBoxNorm_def, one_div, ← Nat.cast_ofNat, ← Nat.cast_pow,
    Real.rpow_inv_natCast_pow (subgroupBoxDiag_re_nonneg hd H f) (by positivity)]

private lemma subgroupBoxDiag_conj {d : ℕ} (H : Fin d → AddSubgroup G) (f : G → ℂ) :
    subgroupBoxDiag H (fun x ↦ starRingEnd ℂ (f x)) = starRingEnd ℂ (subgroupBoxDiag H f) := by
  classical
  rw [subgroupBoxDiag_eq, subgroupBoxDiag_eq, map_expect]
  refine Finset.expect_congr rfl fun _ _ ↦ ?_
  rw [map_expect]
  refine Finset.expect_congr rfl fun _ _ ↦ ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun ω _ ↦ parityConj_conj (cubeWeight ω) _

/-- **Inductive difference formula** for $\Lambda_{\square(H)}(f)$ at degree $d + 1$, slicing
along the last subgroup coordinate $H(\mathrm{last}\,d)$. -/
theorem subgroupBoxDiag_succ_eq_expect_mulDeriv {d : ℕ} (H : Fin (d + 1) → AddSubgroup G)
    [Fintype (H (Fin.last d))] (f : G → ℂ) :
    subgroupBoxDiag H f =
      𝔼 t : H (Fin.last d), subgroupBoxDiag (Fin.init H) (mulDeriv (t : G) f) := by
  let ftLast : Fintype (H (Fin.last d)) := ‹Fintype (H (Fin.last d))›
  classical
  have hstep : subgroupBoxDiag H f =
      @Finset.expect (H (Fin.last d)) ℂ _ _ (@Finset.univ _ ftLast) (fun t ↦
        subgroupBoxDiag (Fin.init H) (fun x ↦ starRingEnd ℂ (mulDeriv (t : G) f x))) := by
    rw [subgroupBoxDiag_eq, expect_comm]
    have hsnoc := @expect_subgroup_snoc d G ℂ _ _ _ H _ _ _
      (fun h ↦ 𝔼 x : G, ∏ ω : (Fin (d + 1) → Bool),
        parityConj (cubeWeight ω) (f (x + cubeShift ω (fun i ↦ (h i : G)))))
    rw [hsnoc]
    refine (expect_fintype_congr _ ftLast _).trans ?_
    refine Finset.expect_congr rfl fun t _ ↦ ?_
    rw [expect_comm, subgroupBoxDiag_eq]
    refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun h' _ ↦ ?_
    rw [prod_boolCube_succ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ω' _ ↦ ?_
    rw [cubeWeight_snoc_false, cubeWeight_snoc_true, add_comm (cubeWeight ω') 1, parityConj_add,
      parityConj_one, (cubeShift_snoc_sub H t h' ω').1, (cubeShift_snoc_sub H t h' ω').2,
      ← add_assoc, ← parityConj_conj, ← parityConj_mul_right, mulDeriv_apply, map_mul,
      starRingEnd_self_apply]
    congr 1
    ring
  rw [hstep]
  refine (expect_fintype_congr ftLast ‹Fintype (H (Fin.last d))› _).trans ?_
  rcases d with _ | d
  · simp_rw [subgroupBoxDiag_zero_dim]
    refine Fintype.expect_equiv (Equiv.neg (H (Fin.last 0))) _ _ fun t ↦ ?_
    exact Fintype.expect_equiv (Equiv.addRight (t : G))
      (fun x ↦ starRingEnd ℂ (mulDeriv (t : G) f x))
      (fun y ↦ mulDeriv ((-t : H (Fin.last 0)) : G) f y) fun x ↦ by
        simp [mulDeriv_apply, add_neg_cancel_right, mul_comm]
  · refine Finset.expect_congr rfl fun t _ ↦ ?_
    rw [subgroupBoxDiag_conj, ← ofReal_subgroupBoxDiag_re (Nat.le_add_left 1 d) (Fin.init H),
      Complex.conj_ofReal]

/-- At degree $d = 1$, $\Lambda_{\square(H)}(f)$ equals the mean squared subgroup average
$\mathbb{E}_{x \in G}\,|\mathbb{E}_{h \in H_0}\,f(x + h)|^2$. -/
theorem subgroupBoxDiag_one_eq_expect_norm_sq (H : Fin 1 → AddSubgroup G) [Fintype (H 0)]
    (f : G → ℂ) :
    subgroupBoxDiag H f = ((𝔼 x : G, ‖𝔼 h : H 0, f (x + (h : G))‖ ^ 2 : ℝ) : ℂ) := by
  classical
  rw [subgroupBoxDiag_succ_eq_expect_norm_sq, Finset.univ_unique, Finset.expect_singleton,
    Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  congr 1
  refine congrArg (· ^ 2) (congrArg norm ?_)
  have hterm (s : H (Fin.last 0)) :
      (∏ ω' : (Fin 0 → Bool), parityConj (cubeWeight ω')
        (f (x + (s : G) +
          cubeShift ω' (fun i ↦ ((default : ∀ i : Fin 0, Fin.init H i) i : G))))) =
        f (x + (s : G)) := by
    rw [Fintype.prod_unique, cubeWeight_zero, parityConj_zero, cubeShift_zero, add_zero]
  simp_rw [hterm]
  exact expect_fintype_congr _ _ _

/-- At degree $d = 1$,
$\|f\|_{\square(![K])}^2 = \mathbb{E}_{x \in G}\,|\mathbb{E}_{h \in K}\,f(x + h)|^2$. -/
theorem subgroupBoxNorm_one_sq (K : AddSubgroup G) [Fintype K] (f : G → ℂ) :
    subgroupBoxNorm ![K] f ^ 2 = 𝔼 x : G, ‖𝔼 h : K, f (x + (h : G))‖ ^ 2 := by
  have hp : subgroupBoxNorm ![K] f ^ 2 = (subgroupBoxDiag ![K] f).re := by
    simpa using subgroupBoxNorm_pow_two_pow (le_refl 1) ![K] f
  rw [hp, @subgroupBoxDiag_one_eq_expect_norm_sq G _ _ ![K] ‹Fintype K› f, Complex.ofReal_re]
  exact Finset.expect_congr rfl fun x _ ↦
    congrArg (· ^ 2) (congrArg norm (expect_fintype_congr _ _ _))

/-- At degree $d = 2$, $\Lambda_{\square(H)}(f)$ equals the double expectation of the iterated
multiplicative derivative over $H_0 \times H_1$. -/
theorem subgroupBoxDiag_two_eq_expect_mulDeriv (H : Fin 2 → AddSubgroup G)
    [Fintype (H 0)] [Fintype (H 1)] (f : G → ℂ) :
    subgroupBoxDiag H f =
      𝔼 h₁ : H 0, 𝔼 h₂ : H 1, 𝔼 x : G, mulDeriv (h₂ : G) (mulDeriv (h₁ : G) f) x := by
  have h1 := @subgroupBoxDiag_succ_eq_expect_mulDeriv G _ _ 1 H ‹Fintype (H 1)› f
  change subgroupBoxDiag H f =
    𝔼 h₂ : H 1, subgroupBoxDiag (Fin.init H) (mulDeriv (h₂ : G) f) at h1
  rw [h1]
  have hinner (h₂ : H 1) :
      subgroupBoxDiag (Fin.init H) (mulDeriv (h₂ : G) f) =
        𝔼 h₁ : H 0, 𝔼 x : G, mulDeriv (h₂ : G) (mulDeriv (h₁ : G) f) x := by
    have h0 := @subgroupBoxDiag_succ_eq_expect_mulDeriv G _ _ 0 (Fin.init H) ‹Fintype (H 0)›
      (mulDeriv (h₂ : G) f)
    change subgroupBoxDiag (Fin.init H) (mulDeriv (h₂ : G) f) =
      𝔼 h₁ : H 0, subgroupBoxDiag (Fin.init (Fin.init H)) (mulDeriv (h₁ : G) (mulDeriv (h₂ : G) f))
      at h0
    rw [h0]
    refine Finset.expect_congr rfl fun h₁ _ ↦ ?_
    rw [subgroupBoxDiag_zero_dim]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    simp only [mulDeriv_apply, map_mul, starRingEnd_self_apply]
    rw [show x + (h₂ : G) + (h₁ : G) = x + (h₁ : G) + (h₂ : G) by abel]
    ring
  simp_rw [hinner]
  rw [expect_comm]

/-- At degree $d = 2$, $\|f\|_{\square(![H_1, H_2])}^4$ equals the real part of the
subgroup-indexed multiplicative quadruple expectation. -/
theorem subgroupBoxNorm_two_pow_four_eq_expect (H₁ H₂ : AddSubgroup G)
    [Fintype H₁] [Fintype H₂] (f : G → ℂ) :
    subgroupBoxNorm ![H₁, H₂] f ^ 4 =
      (𝔼 x : G, 𝔼 h₁ : H₁, 𝔼 h₂ : H₂,
        f (x + (h₁ : G) + (h₂ : G)) * starRingEnd ℂ (f (x + (h₁ : G))) *
          starRingEnd ℂ (f (x + (h₂ : G))) * f x).re := by
  have hp : subgroupBoxNorm ![H₁, H₂] f ^ 4 = (subgroupBoxDiag ![H₁, H₂] f).re := by
    simpa using subgroupBoxNorm_pow_two_pow (by decide : 1 ≤ 2) ![H₁, H₂] f
  have h2 := @subgroupBoxDiag_two_eq_expect_mulDeriv G _ _ ![H₁, H₂] ‹Fintype H₁› ‹Fintype H₂› f
  change subgroupBoxDiag ![H₁, H₂] f =
    𝔼 h₁ : H₁, 𝔼 h₂ : H₂, 𝔼 x : G, mulDeriv (h₂ : G) (mulDeriv (h₁ : G) f) x at h2
  rw [hp, h2]
  refine congrArg Complex.re ?_
  have hswap : (𝔼 h₁ : H₁, 𝔼 h₂ : H₂, 𝔼 x : G, mulDeriv (h₂ : G) (mulDeriv (h₁ : G) f) x) =
      𝔼 x : G, 𝔼 h₁ : H₁, 𝔼 h₂ : H₂, mulDeriv (h₂ : G) (mulDeriv (h₁ : G) f) x := by
    simp_rw [expect_comm (s := (univ : Finset H₂)) (t := (univ : Finset G))]
    rw [expect_comm]
  rw [hswap]
  refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun h₁ _ ↦
    Finset.expect_congr rfl fun h₂ _ ↦ ?_
  simp only [mulDeriv_apply, map_mul, starRingEnd_self_apply]
  rw [show x + (h₂ : G) + (h₁ : G) = x + (h₁ : G) + (h₂ : G) by abel]
  ring
end SlicingPositivity

/-! ### Full-Group Equivalence, Trivial Subgroup, Basic Laws, and Reindexing -/
section EquivalenceAndProperties
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- When every subgroup equals `⊤`, `AddCommGroup.subgroupBoxDiag` coincides with
`AddCommGroup.gowersBoxDiag`. -/
@[simp, grind =] theorem subgroupBoxDiag_top (d : ℕ) (f : G → ℂ) :
    subgroupBoxDiag (fun _ : Fin d ↦ (⊤ : AddSubgroup G)) f = gowersBoxDiag d f := by
  classical
  rw [subgroupBoxDiag_eq, gowersBoxDiag_def, gowersBoxInner_def]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  let e : (∀ _ : Fin d, (⊤ : AddSubgroup G)) ≃ (Fin d → G) :=
    ⟨fun h i ↦ (h i : G), fun h i ↦ ⟨h i, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact Fintype.expect_equiv e _ _ fun _ ↦ rfl

/-- When every subgroup equals `⊤`, `AddCommGroup.subgroupBoxNorm` coincides with
`AddCommGroup.gowersNorm`. -/
@[simp, grind =] theorem subgroupBoxNorm_top (d : ℕ) (f : G → ℂ) :
    subgroupBoxNorm (fun _ : Fin d ↦ (⊤ : AddSubgroup G)) f = gowersNorm d f := by
  rw [subgroupBoxNorm_def, gowersNorm_def, subgroupBoxDiag_top]

/-- When every subgroup equals `⊥` and $d \ge 1$, `AddCommGroup.subgroupBoxDiag` equals the
$L^{2^d}$ moment $\mathbb{E}_{x \in G}\,|f(x)|^{2^d}$. -/
theorem subgroupBoxDiag_bot {d : ℕ} (hd : 1 ≤ d) (f : G → ℂ) :
    subgroupBoxDiag (fun _ : Fin d ↦ (⊥ : AddSubgroup G)) f =
      ((𝔼 x : G, ‖f x‖ ^ (2 ^ d) : ℝ) : ℂ) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k generalizing f with
  | zero =>
    rw [subgroupBoxDiag_one_eq_expect_norm_sq]
    congr 1
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [Finset.univ_unique, Finset.expect_singleton,
      Subsingleton.elim (default : ↥(⊥ : AddSubgroup G)) 0, AddSubgroup.coe_zero, add_zero,
      show 2 ^ (0 + 1) = 2 by rfl]
  | succ k ih =>
    rw [subgroupBoxDiag_succ_eq_expect_mulDeriv, Finset.univ_unique, Finset.expect_singleton,
      Subsingleton.elim (default : ↥(⊥ : AddSubgroup G)) 0, AddSubgroup.coe_zero]
    have hinit : Fin.init (fun _ : Fin (k + 1 + 1) ↦ (⊥ : AddSubgroup G)) =
        fun _ : Fin (k + 1) ↦ (⊥ : AddSubgroup G) := rfl
    rw [hinit, ih (mulDeriv (0 : G) f)]
    refine congrArg (fun r : ℝ ↦ (r : ℂ)) (Finset.expect_congr rfl fun x _ ↦ ?_)
    rw [mulDeriv_zero_step, Complex.norm_pow, Complex.norm_real, norm_norm, ← pow_mul,
      show 2 * 2 ^ (k + 1) = 2 ^ (k + 1 + 1) by ring]

/-- When every subgroup equals `⊥` and $d \ge 1$, `AddCommGroup.subgroupBoxNorm` equals the
$L^{2^d}(G)$ norm $(\mathbb{E}_{x \in G}\,|f(x)|^{2^d})^{1/2^d}$. -/
theorem subgroupBoxNorm_bot {d : ℕ} (hd : 1 ≤ d) (f : G → ℂ) :
    subgroupBoxNorm (fun _ : Fin d ↦ (⊥ : AddSubgroup G)) f =
      (𝔼 x : G, ‖f x‖ ^ (2 ^ d)) ^ ((1 : ℝ) / (2 ^ d : ℝ)) := by
  rw [subgroupBoxNorm_def, subgroupBoxDiag_bot hd, Complex.ofReal_re]

/-- At $f = 0$, $\|0\|_{\square(H)} = 0$. -/
@[simp, grind =] theorem subgroupBoxNorm_zero {d : ℕ} (H : Fin d → AddSubgroup G) :
    subgroupBoxNorm H (0 : G → ℂ) = 0 := by
  classical
  have hdiag : subgroupBoxDiag H (0 : G → ℂ) = 0 := by
    rw [subgroupBoxDiag_eq]
    refine Finset.expect_eq_zero fun _ _ ↦ Finset.expect_eq_zero fun _ _ ↦ ?_
    exact Finset.prod_eq_zero (Finset.mem_univ (fun _ ↦ false)) (by simp)
  rw [subgroupBoxNorm_def, hdiag, Complex.zero_re, Real.zero_rpow (by positivity)]

/-- Scalar homogeneity $\|c \cdot f\|_{\square(H)} = \|c\|\,\|f\|_{\square(H)}$ for $d \ge 1$. -/
theorem subgroupBoxNorm_smul {d : ℕ} (hd : 1 ≤ d) (H : Fin d → AddSubgroup G) (c : ℂ)
    (f : G → ℂ) :
    subgroupBoxNorm H (c • f) = ‖c‖ * subgroupBoxNorm H f := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hprod_c (x : G) (s : H (Fin.last k)) (h' : ∀ i : Fin k, Fin.init H i) :
      (∏ ω' : (Fin k → Bool), parityConj (cubeWeight ω')
        ((c • f) (x + (s : G) + cubeShift ω' (fun i ↦ (h' i : G))))) =
      (∏ ω' : (Fin k → Bool), parityConj (cubeWeight ω') c) *
        (∏ ω' : (Fin k → Bool), parityConj (cubeWeight ω')
          (f (x + (s : G) + cubeShift ω' (fun i ↦ (h' i : G))))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ parityConj_mul_right _ _ _
  have hre : (subgroupBoxDiag H (c • f)).re =
      ‖c‖ ^ (2 ^ (k + 1)) * (subgroupBoxDiag H f).re := by
    rw [subgroupBoxDiag_succ_re, subgroupBoxDiag_succ_re, mul_expect]
    refine Finset.expect_congr rfl fun h' _ ↦ ?_
    rw [mul_expect]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    simp_rw [hprod_c, ← mul_expect, norm_mul,
      show ‖∏ ω' : (Fin k → Bool), parityConj (cubeWeight ω') c‖ = ‖c‖ ^ (2 ^ k) by
        rw [norm_prod]; simp,
      mul_pow, ← pow_mul, show 2 ^ k * 2 = 2 ^ (k + 1) by ring]
  rw [subgroupBoxNorm_def, hre, Real.mul_rpow (pow_nonneg (norm_nonneg c) _)
    (subgroupBoxDiag_re_nonneg hd H f), subgroupBoxNorm_def,
    show ((1 : ℝ) / (2 ^ (k + 1) : ℝ)) = (((2 ^ (k + 1) : ℕ) : ℝ))⁻¹ by
      rw [one_div, Nat.cast_pow, Nat.cast_ofNat],
    Real.pow_rpow_inv_natCast (norm_nonneg c) (by positivity)]

/-- Conjugation symmetry $\|\overline{f}\|_{\square(H)} = \|f\|_{\square(H)}$. -/
@[simp, grind =] theorem subgroupBoxNorm_conj {d : ℕ} (H : Fin d → AddSubgroup G) (f : G → ℂ) :
    subgroupBoxNorm H (starRingEnd ℂ ∘ f) = subgroupBoxNorm H f := by
  rw [subgroupBoxNorm_def, subgroupBoxNorm_def,
    show (subgroupBoxDiag H (starRingEnd ℂ ∘ f)).re = (subgroupBoxDiag H f).re from by
      change (subgroupBoxDiag H (fun x ↦ starRingEnd ℂ (f x))).re = _
      rw [subgroupBoxDiag_conj]; rfl]

/-- Translation invariance $\|x \mapsto f(x + a)\|_{\square(H)} = \|f\|_{\square(H)}$. -/
theorem subgroupBoxNorm_translate {d : ℕ} (H : Fin d → AddSubgroup G) (f : G → ℂ) (a : G) :
    subgroupBoxNorm H (fun x ↦ f (x + a)) = subgroupBoxNorm H f := by
  classical
  have hdiag : subgroupBoxDiag H (fun x ↦ f (x + a)) = subgroupBoxDiag H f := by
    rw [subgroupBoxDiag_eq, subgroupBoxDiag_eq]
    refine Fintype.expect_equiv (Equiv.addRight a) _ _ fun x ↦
      Finset.expect_congr rfl fun h _ ↦ Finset.prod_congr rfl fun ω _ ↦ ?_
    simpa only [Equiv.coe_addRight] using congr_arg (fun y ↦ parityConj (cubeWeight ω) (f y))
      (show x + cubeShift ω (fun i ↦ (h i : G)) + a =
        x + a + cubeShift ω (fun i ↦ (h i : G)) by abel)
  rw [subgroupBoxNorm_def, subgroupBoxNorm_def, hdiag]

/-- Constant unit function has subgroup Gowers box norm $1$. -/
@[simp, grind =] theorem subgroupBoxNorm_one_const {d : ℕ} (H : Fin d → AddSubgroup G) :
    subgroupBoxNorm H (1 : G → ℂ) = 1 := by
  classical
  have hdiag : subgroupBoxDiag H (1 : G → ℂ) = 1 := by
    rw [subgroupBoxDiag_eq]
    exact (Finset.expect_congr rfl fun _ _ ↦
      (Finset.expect_congr rfl fun _ _ ↦ Finset.prod_eq_one fun _ _ ↦
        parityConj_one_right _).trans (Finset.expect_const univ_nonempty 1)).trans
      (Finset.expect_const univ_nonempty 1)
  rw [subgroupBoxNorm_def, hdiag, Complex.one_re, Real.one_rpow]

private def subgroupPiCongrLeft {d : ℕ} (H : Fin d → AddSubgroup G) (e : Fin d ≃ Fin d) :
    (∀ i : Fin d, H (e i)) ≃ (∀ j : Fin d, H j) where
  toFun h j := ⟨(h (e.symm j) : G),
    cast (congrArg (fun k ↦ (h (e.symm j) : G) ∈ H k) (e.apply_symm_apply j))
      (h (e.symm j)).property⟩
  invFun h' i := ⟨(h' (e i) : G), (h' (e i)).property⟩
  left_inv h := funext fun i ↦ Subtype.ext (congrArg (fun k ↦ (h k : G)) (e.symm_apply_apply i))
  right_inv h' := funext fun j ↦ Subtype.ext (congrArg (fun k ↦ (h' k : G)) (e.apply_symm_apply j))

/-- Coordinate permutation invariance of `AddCommGroup.subgroupBoxDiag`. -/
theorem subgroupBoxDiag_reindex {d : ℕ} (H : Fin d → AddSubgroup G) (e : Fin d ≃ Fin d)
    (f : G → ℂ) : subgroupBoxDiag (H ∘ e) f = subgroupBoxDiag H f := by
  classical
  rw [subgroupBoxDiag_eq, subgroupBoxDiag_eq]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  refine Fintype.expect_equiv (subgroupPiCongrLeft H e) _ _ fun h ↦ ?_
  let eB : (Fin d → Bool) ≃ (Fin d → Bool) :=
    ⟨fun ω j ↦ ω (e.symm j), fun ω i ↦ ω (e i),
      fun ω ↦ funext fun i ↦ congrArg ω (e.symm_apply_apply i),
      fun ω ↦ funext fun j ↦ congrArg ω (e.apply_symm_apply j)⟩
  refine Fintype.prod_equiv eB _ _ fun ω ↦ ?_
  have hw : cubeWeight (eB ω) = cubeWeight ω := by
    rw [cubeWeight_def, cubeWeight_def]
    refine (Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_).symm
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [eB] using hi
    · intro i₁ _ i₂ _ hi
      exact e.injective hi
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [eB] using hj
  have hs : cubeShift (eB ω) (fun j ↦ ((subgroupPiCongrLeft H e h j : H j) : G)) =
      cubeShift ω (fun i ↦ ((h i : H (e i)) : G)) := by
    rw [cubeShift_def, cubeShift_def]
    refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
    have hcoe (j k : Fin d) (hjk : j = k) : (h j : G) = (h k : G) := by subst hjk; rfl
    have hb : ω (e.symm (e i)) = ω i := congrArg ω (e.symm_apply_apply i)
    have hc : (h (e.symm (e i)) : G) = (h i : G) := hcoe _ _ (e.symm_apply_apply i)
    simp only [eB, subgroupPiCongrLeft, Equiv.coe_fn_mk]
    by_cases h1 : ω i = true <;> by_cases h2 : ω (e.symm (e i)) = true
    · simp [h1, hc]
    · exact absurd (hb.symm ▸ h1) h2
    · exact absurd (hb ▸ h2) h1
    · simp [h1]
  rw [hw, hs]

/-- Coordinate permutation invariance of `AddCommGroup.subgroupBoxNorm`. -/
theorem subgroupBoxNorm_reindex {d : ℕ} (H : Fin d → AddSubgroup G) (e : Fin d ≃ Fin d)
    (f : G → ℂ) : subgroupBoxNorm (H ∘ e) f = subgroupBoxNorm H f := by
  rw [subgroupBoxNorm_def, subgroupBoxNorm_def, subgroupBoxDiag_reindex]
end EquivalenceAndProperties

/-! ### Subgroup Monotonicity and Comparison Bounds -/
section SubgroupMonotonicity
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Single-coordinate subgroup difference expectation equals the mean squared subgroup average. -/
theorem expect_mulDeriv_subgroup_eq_expect_norm_sq (H : AddSubgroup G) [Fintype H]
    (g : G → ℂ) :
    (𝔼 x : G, 𝔼 h : H, mulDeriv (h : G) g x) =
      ((𝔼 x : G, ‖𝔼 h : H, g (x + (h : G))‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := @subgroupBoxDiag_one_eq_expect_norm_sq G _ _ ![H] ‹Fintype H› g
  change subgroupBoxDiag ![H] g = ((𝔼 x : G, ‖𝔼 h : H, g (x + (h : G))‖ ^ 2 : ℝ) : ℂ) at h1
  have h2 := @subgroupBoxDiag_succ_eq_expect_mulDeriv G _ _ 0 ![H] ‹Fintype H› g
  change subgroupBoxDiag ![H] g =
    𝔼 h : H, subgroupBoxDiag (Fin.init ![H]) (mulDeriv (h : G) g) at h2
  rw [← h1, h2]
  have hz (h : H) :
      subgroupBoxDiag (Fin.init ![H]) (mulDeriv (h : G) g) = 𝔼 x : G, mulDeriv (h : G) g x :=
    subgroupBoxDiag_zero_dim _ _
  simp_rw [hz]
  rw [expect_comm]

/-- Averaging over a larger subgroup $H \ge K$ decreases the mean squared coset average:
$\mathbb{E}_{x \in G}\,|\mathbb{E}_{h \in H}\,g(x+h)|^2 \le
\mathbb{E}_{x \in G}\,|\mathbb{E}_{k \in K}\,g(x+k)|^2$. -/
theorem expect_norm_sq_expect_subgroup_le_of_le {K H : AddSubgroup G} [Fintype K] [Fintype H]
    (hKH : K ≤ H) (g : G → ℂ) :
    (𝔼 x : G, ‖𝔼 h : H, g (x + (h : G))‖ ^ 2) ≤
      𝔼 x : G, ‖𝔼 k : K, g (x + (k : G))‖ ^ 2 := by
  have havg (x : G) :
      (𝔼 h : H, g (x + (h : G))) = 𝔼 h : H, 𝔼 k : K, g (x + (h : G) + (k : G)) := by
    rw [← Fintype.expect_const (ι := K) (𝔼 h : H, g (x + (h : G)))]
    conv_rhs => rw [expect_comm]
    refine Finset.expect_congr rfl fun k _ ↦ ?_
    let kH : H := ⟨(k : G), hKH k.property⟩
    refine (Fintype.expect_equiv (Equiv.addRight kH)
      (fun h : H ↦ g (x + (h : G) + (k : G))) (fun h : H ↦ g (x + (h : G))) fun h ↦ ?_).symm
    simp only [Equiv.coe_addRight, AddSubgroup.coe_add, kH, add_assoc]
  have hpt (x : G) :
      ‖𝔼 h : H, g (x + (h : G))‖ ^ 2 ≤ 𝔼 h : H, ‖𝔼 k : K, g (x + (h : G) + (k : G))‖ ^ 2 := by
    rw [havg x]
    have h1 : ‖𝔼 h : H, 𝔼 k : K, g (x + (h : G) + (k : G))‖ ^ 2 ≤
        (𝔼 h : H, ‖𝔼 k : K, g (x + (h : G) + (k : G))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_expect_finset_le univ _) 2
    have hcs := Finset.expect_mul_sq_le_sq_mul_sq (univ : Finset H) (fun _ ↦ (1 : ℝ))
      (fun h ↦ ‖𝔼 k : K, g (x + (h : G) + (k : G))‖)
    simp only [one_mul, one_pow, Finset.expect_const univ_nonempty] at hcs
    exact h1.trans hcs
  refine (Finset.expect_le_expect fun x _ ↦ hpt x).trans_eq ?_
  rw [expect_comm]
  have hshift (h : H) :
      (𝔼 x : G, ‖𝔼 k : K, g (x + (h : G) + (k : G))‖ ^ 2) =
        𝔼 y : G, ‖𝔼 k : K, g (y + (k : G))‖ ^ 2 :=
    Fintype.expect_equiv (Equiv.addRight (h : G)) _ _ fun _ ↦ rfl
  simp_rw [hshift]
  exact Fintype.expect_const _

private lemma subgroupBoxDiag_re_le_of_last_le {d : ℕ} {K H : Fin (d + 1) → AddSubgroup G}
    (hinit : Fin.init K = Fin.init H) (hlast : K (Fin.last d) ≤ H (Fin.last d)) (f : G → ℂ) :
    (subgroupBoxDiag H f).re ≤ (subgroupBoxDiag K f).re := by
  classical
  rw [subgroupBoxDiag_succ_re, subgroupBoxDiag_succ_re]
  have hconv : (𝔼 h' : (∀ i : Fin d, Fin.init H i), 𝔼 x : G,
      ‖𝔼 s : H (Fin.last d), ∏ ω' : (Fin d → Bool), parityConj (cubeWeight ω')
        (f (x + (s : G) + cubeShift ω' (fun i ↦ (h' i : G))))‖ ^ 2) ≤
      𝔼 h' : (∀ i : Fin d, Fin.init H i), 𝔼 x : G,
        ‖𝔼 s : K (Fin.last d), ∏ ω' : (Fin d → Bool), parityConj (cubeWeight ω')
          (f (x + (s : G) + cubeShift ω' (fun i ↦ (h' i : G))))‖ ^ 2 := by
    refine Finset.expect_le_expect fun h' _ ↦ ?_
    exact expect_norm_sq_expect_subgroup_le_of_le hlast
      (fun y ↦ ∏ ω' : (Fin d → Bool),
        parityConj (cubeWeight ω') (f (y + cubeShift ω' (fun i ↦ (h' i : G)))))
  refine hconv.trans_eq ?_
  let e : (∀ i : Fin d, Fin.init H i) ≃ (∀ i : Fin d, Fin.init K i) :=
    ⟨fun h' i ↦ ⟨(h' i : G), (congrFun hinit i).symm ▸ (h' i).property⟩,
     fun h' i ↦ ⟨(h' i : G), congrFun hinit i ▸ (h' i).property⟩,
     fun _ ↦ funext fun _ ↦ Subtype.ext rfl,
     fun _ ↦ funext fun _ ↦ Subtype.ext rfl⟩
  refine Fintype.expect_equiv e _ _ fun h' ↦ ?_
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  congr 1

/-- **Subgroup monotonicity (diagonal box expectation form)**: if $1 \le d$ and $K_i \le H_i$
for all $i \in \mathrm{Fin}\,d$, then
$\mathrm{Re}\,\Lambda_{\square(H)}(f) \le \mathrm{Re}\,\Lambda_{\square(K)}(f)$. -/
theorem subgroupBoxDiag_re_le_of_le {d : ℕ} (hd : 1 ≤ d) {K H : Fin d → AddSubgroup G}
    (hle : ∀ i : Fin d, K i ≤ H i) (f : G → ℂ) :
    (subgroupBoxDiag H f).re ≤ (subgroupBoxDiag K f).re := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  let Hstep : ℕ → Fin (k + 1) → AddSubgroup G := fun m i ↦ if i.val < m then K i else H i
  have hstep_le (m : ℕ) : (subgroupBoxDiag (Hstep m) f).re ≤
      (subgroupBoxDiag (Hstep (m + 1)) f).re := by
    by_cases hm : m < k + 1
    · let j : Fin (k + 1) := ⟨m, hm⟩
      let e : Fin (k + 1) ≃ Fin (k + 1) := Equiv.swap j (Fin.last k)
      rw [← subgroupBoxDiag_reindex (Hstep m) e f, ← subgroupBoxDiag_reindex (Hstep (m + 1)) e f]
      refine subgroupBoxDiag_re_le_of_last_le ?_ ?_ f
      · ext i x
        have hne : e i.castSucc ≠ j := by
          intro hq
          have := e.injective (hq.trans (Equiv.swap_apply_right j (Fin.last k)).symm)
          exact Fin.castSucc_ne_last i this
        have hne_val : (e i.castSucc).val ≠ m := fun hv ↦ hne (Fin.ext hv)
        simp only [Fin.init, Function.comp_apply, Hstep]
        have hlt_iff : (e i.castSucc).val < m + 1 ↔ (e i.castSucc).val < m := by omega
        simp only [hlt_iff]
      · have he_last : e (Fin.last k) = j := Equiv.swap_apply_right j (Fin.last k)
        have hL : (Hstep (m + 1) ∘ e) (Fin.last k) = K j := by
          simp only [Function.comp_apply, he_last, Hstep, j]
          exact ite_eq_left (Nat.lt_succ_self m)
        have hR : (Hstep m ∘ e) (Fin.last k) = H j := by
          simp only [Function.comp_apply, he_last, Hstep, j]
          exact ite_eq_right (lt_irrefl m)
        rw [hL, hR]
        exact hle j
    · have heq : Hstep m = Hstep (m + 1) := by
        ext i x
        have hi : i.val < m := lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hm)
        have hi1 : i.val < m + 1 := Nat.lt_succ_of_lt hi
        simp [Hstep, hi, hi1]
      rw [heq]
  have hchain (m : ℕ) : (subgroupBoxDiag (Hstep 0) f).re ≤ (subgroupBoxDiag (Hstep m) f).re := by
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact ih.trans (hstep_le m)
  have h0 : Hstep 0 = H := by ext i x; simp [Hstep]
  have hend : Hstep (k + 1) = K := by ext i x; simp [Hstep, i.isLt]
  simpa only [h0, hend] using hchain (k + 1)

/-- **Subgroup monotonicity (norm form)**: if $1 \le d$ and $K_i \le H_i$ for all
$i \in \mathrm{Fin}\,d$, then $\|f\|_{\square(H)} \le \|f\|_{\square(K)}$. -/
theorem subgroupBoxNorm_le_of_le {d : ℕ} (hd : 1 ≤ d) {K H : Fin d → AddSubgroup G}
    (hle : ∀ i : Fin d, K i ≤ H i) (f : G → ℂ) :
    subgroupBoxNorm H f ≤ subgroupBoxNorm K f := by
  rw [subgroupBoxNorm_def, subgroupBoxNorm_def]
  exact Real.rpow_le_rpow (subgroupBoxDiag_re_nonneg hd H f)
    (subgroupBoxDiag_re_le_of_le hd hle f) (by positivity)

/-- Every subgroup Gowers box norm dominates the full-group Gowers $U^d$ norm ($d \ge 1$):
$\|f\|_{U^d(G)} \le \|f\|_{\square(H)}$. -/
theorem gowersNorm_le_subgroupBoxNorm {d : ℕ} (hd : 1 ≤ d) (H : Fin d → AddSubgroup G)
    (f : G → ℂ) : gowersNorm d f ≤ subgroupBoxNorm H f := by
  rw [← subgroupBoxNorm_top d f]
  exact subgroupBoxNorm_le_of_le hd (fun _ ↦ le_top) f

/-- $L^{2^d}$ upper bound
$\|f\|_{\square(H)} \le (\mathbb{E}_{x \in G}\,|f(x)|^{2^d})^{1/2^d}$ for every $d \ge 1$. -/
theorem subgroupBoxNorm_le_expect_norm_pow {d : ℕ} (hd : 1 ≤ d) (H : Fin d → AddSubgroup G)
    (f : G → ℂ) :
    subgroupBoxNorm H f ≤ (𝔼 x : G, ‖f x‖ ^ (2 ^ d)) ^ ((1 : ℝ) / (2 ^ d : ℝ)) := by
  rw [← subgroupBoxNorm_bot hd f]
  exact subgroupBoxNorm_le_of_le hd (fun _ ↦ bot_le) f

/-- Pointwise $1$-bounded functions have subgroup Gowers box norm at most $1$ for
every $d \ge 1$. -/
theorem subgroupBoxNorm_le_one_of_norm_le_one {d : ℕ} (hd : 1 ≤ d)
    (H : Fin d → AddSubgroup G) {f : G → ℂ} (hf : ∀ x : G, ‖f x‖ ≤ 1) :
    subgroupBoxNorm H f ≤ 1 :=
  (subgroupBoxNorm_le_expect_norm_pow hd H f).trans
    ((Real.rpow_le_rpow (Finset.expect_nonneg fun _ _ ↦ by positivity)
      (Finset.expect_le univ_nonempty fun x _ ↦ pow_le_one₀ (norm_nonneg _) (hf x))
      (by positivity)).trans_eq (Real.one_rpow _))
end SubgroupMonotonicity

/-! ### Product-Group Directional Gowers Fiber Identities -/
section ProductGroupHelpers
variable {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]

private lemma range_inl_eq_prod_top_bot :
    AddMonoidHom.range (AddMonoidHom.inl G₁ G₂) =
      AddSubgroup.prod (⊤ : AddSubgroup G₁) (⊥ : AddSubgroup G₂) := by
  ext ⟨x₁, x₂⟩
  simp [AddSubgroup.mem_prod, eq_comm]

private lemma range_inr_eq_prod_bot_top :
    AddMonoidHom.range (AddMonoidHom.inr G₁ G₂) =
      AddSubgroup.prod (⊥ : AddSubgroup G₁) (⊤ : AddSubgroup G₂) := by
  ext ⟨x₁, x₂⟩
  simp [AddSubgroup.mem_prod, eq_comm]

private lemma cubeShift_prod_zero_fst {d : ℕ} (ω : Fin d → Bool) (h₂ : Fin d → G₂) :
    cubeShift ω (fun i ↦ ((0 : G₁), h₂ i)) = (0, cubeShift ω h₂) := by
  rw [cubeShift_def, cubeShift_def]
  ext
  · rw [Prod.fst_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> rfl
  · rw [Prod.snd_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl

private lemma cubeShift_prod_zero_snd {d : ℕ} (ω : Fin d → Bool) (h₁ : Fin d → G₁) :
    cubeShift ω (fun i ↦ (h₁ i, (0 : G₂))) = (cubeShift ω h₁, 0) := by
  rw [cubeShift_def, cubeShift_def]
  ext
  · rw [Prod.fst_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
  · rw [Prod.snd_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> rfl
end ProductGroupHelpers

section ProductGroupFibers
variable {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [Fintype G₁] [Fintype G₂]

/-- Product-group vertical fiber formula for `AddCommGroup.subgroupBoxDiag` along
$\bot \times \top \le G_1 \times G_2$. -/
theorem subgroupBoxDiag_prod_bot_top (d : ℕ) (f : G₁ × G₂ → ℂ) :
    subgroupBoxDiag (fun _ : Fin d ↦ AddSubgroup.prod (⊥ : AddSubgroup G₁) (⊤ : AddSubgroup G₂))
      f = 𝔼 x₁ : G₁, gowersBoxDiag d (fun x₂ ↦ f (x₁, x₂)) := by
  classical
  rw [subgroupBoxDiag_eq, ← Finset.univ_product_univ, Finset.expect_product]
  refine Finset.expect_congr rfl fun x₁ _ ↦ ?_
  rw [gowersBoxDiag_def, gowersBoxInner_def]
  refine Finset.expect_congr rfl fun x₂ _ ↦ ?_
  let e : (∀ _ : Fin d, AddSubgroup.prod (⊥ : AddSubgroup G₁) (⊤ : AddSubgroup G₂)) ≃
      (Fin d → G₂) :=
    { toFun := fun h i ↦ (h i : G₁ × G₂).2
      invFun := fun h₂ i ↦ ⟨(0, h₂ i), ⟨rfl, trivial⟩⟩
      left_inv := fun h ↦ funext fun i ↦ Subtype.ext (Prod.ext ((h i).property.1).symm rfl)
      right_inv := fun _ ↦ rfl }
  refine Fintype.expect_equiv e _ _ fun h ↦ Finset.prod_congr rfl fun ω _ ↦ ?_
  have hcoe : (fun i ↦ ((h i : AddSubgroup.prod (⊥ : AddSubgroup G₁) (⊤ : AddSubgroup G₂)) :
      G₁ × G₂)) = fun i ↦ (0, e h i) := by
    ext i
    · exact (h i).property.1
    · rfl
  rw [hcoe, cubeShift_prod_zero_fst, Prod.mk_add_mk, add_zero]

/-- Product-group horizontal fiber formula for `AddCommGroup.subgroupBoxDiag` along
$\top \times \bot \le G_1 \times G_2$. -/
theorem subgroupBoxDiag_prod_top_bot (d : ℕ) (f : G₁ × G₂ → ℂ) :
    subgroupBoxDiag (fun _ : Fin d ↦ AddSubgroup.prod (⊤ : AddSubgroup G₁) (⊥ : AddSubgroup G₂))
      f = 𝔼 x₂ : G₂, gowersBoxDiag d (fun x₁ ↦ f (x₁, x₂)) := by
  classical
  rw [subgroupBoxDiag_eq, ← Finset.univ_product_univ, Finset.expect_product, expect_comm]
  refine Finset.expect_congr rfl fun x₂ _ ↦ ?_
  rw [gowersBoxDiag_def, gowersBoxInner_def]
  refine Finset.expect_congr rfl fun x₁ _ ↦ ?_
  let e : (∀ _ : Fin d, AddSubgroup.prod (⊤ : AddSubgroup G₁) (⊥ : AddSubgroup G₂)) ≃
      (Fin d → G₁) :=
    { toFun := fun h i ↦ (h i : G₁ × G₂).1
      invFun := fun h₁ i ↦ ⟨(h₁ i, 0), ⟨trivial, rfl⟩⟩
      left_inv := fun h ↦ funext fun i ↦ Subtype.ext (Prod.ext rfl ((h i).property.2).symm)
      right_inv := fun _ ↦ rfl }
  refine Fintype.expect_equiv e _ _ fun h ↦ Finset.prod_congr rfl fun ω _ ↦ ?_
  have hcoe : (fun i ↦ ((h i : AddSubgroup.prod (⊤ : AddSubgroup G₁) (⊥ : AddSubgroup G₂)) :
      G₁ × G₂)) = fun i ↦ (e h i, 0) := by
    ext i
    · rfl
    · exact (h i).property.2
  rw [hcoe, cubeShift_prod_zero_snd, Prod.mk_add_mk, add_zero]

/-- Product-group vertical fiber identity for `AddCommGroup.subgroupBoxNorm`:
$\|f\|_{\square(\bot \times \top, \dots, \bot \times \top)}^{2^d} =
\mathbb{E}_{x_1 \in G_1}\,\|f(x_1, \cdot)\|_{U^d(G_2)}^{2^d}$ for $d \ge 1$. -/
theorem subgroupBoxNorm_prod_bot_top_pow {d : ℕ} (hd : 1 ≤ d) (f : G₁ × G₂ → ℂ) :
    subgroupBoxNorm (fun _ : Fin d ↦ AddSubgroup.prod (⊥ : AddSubgroup G₁) (⊤ : AddSubgroup G₂))
        f ^ (2 ^ d) =
      𝔼 x₁ : G₁, gowersNorm d (fun x₂ ↦ f (x₁, x₂)) ^ (2 ^ d) := by
  rw [subgroupBoxNorm_pow_two_pow hd, subgroupBoxDiag_prod_bot_top]
  have hre : (𝔼 x₁ : G₁, gowersBoxDiag d (fun x₂ ↦ f (x₁, x₂))) =
      ((𝔼 x₁ : G₁, gowersNorm d (fun x₂ ↦ f (x₁, x₂)) ^ (2 ^ d) : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun x₁ _ ↦ ?_
    rw [gowersNorm_pow_two_pow hd, ofReal_gowersBoxDiag_re hd]
  rw [hre, Complex.ofReal_re]

/-- Product-group horizontal fiber identity for `AddCommGroup.subgroupBoxNorm`:
$\|f\|_{\square(\top \times \bot, \dots, \top \times \bot)}^{2^d} =
\mathbb{E}_{x_2 \in G_2}\,\|f(\cdot, x_2)\|_{U^d(G_1)}^{2^d}$ for $d \ge 1$. -/
theorem subgroupBoxNorm_prod_top_bot_pow {d : ℕ} (hd : 1 ≤ d) (f : G₁ × G₂ → ℂ) :
    subgroupBoxNorm (fun _ : Fin d ↦ AddSubgroup.prod (⊤ : AddSubgroup G₁) (⊥ : AddSubgroup G₂))
        f ^ (2 ^ d) =
      𝔼 x₂ : G₂, gowersNorm d (fun x₁ ↦ f (x₁, x₂)) ^ (2 ^ d) := by
  rw [subgroupBoxNorm_pow_two_pow hd, subgroupBoxDiag_prod_top_bot]
  have hre : (𝔼 x₂ : G₂, gowersBoxDiag d (fun x₁ ↦ f (x₁, x₂))) =
      ((𝔼 x₂ : G₂, gowersNorm d (fun x₁ ↦ f (x₁, x₂)) ^ (2 ^ d) : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun x₂ _ ↦ ?_
    rw [gowersNorm_pow_two_pow hd, ofReal_gowersBoxDiag_re hd]
  rw [hre, Complex.ofReal_re]

/-- Directional fiber identity along `AddMonoidHom.range (AddMonoidHom.inr G₁ G₂)` for $d \ge 1$. -/
theorem subgroupBoxNorm_range_inr_pow {d : ℕ} (hd : 1 ≤ d) (f : G₁ × G₂ → ℂ) :
    subgroupBoxNorm (fun _ : Fin d ↦ AddMonoidHom.range (AddMonoidHom.inr G₁ G₂)) f ^ (2 ^ d) =
      𝔼 x₁ : G₁, gowersNorm d (fun x₂ ↦ f (x₁, x₂)) ^ (2 ^ d) := by
  simp_rw [range_inr_eq_prod_bot_top]
  exact subgroupBoxNorm_prod_bot_top_pow hd f

/-- Directional fiber identity along `AddMonoidHom.range (AddMonoidHom.inl G₁ G₂)` for $d \ge 1$. -/
theorem subgroupBoxNorm_range_inl_pow {d : ℕ} (hd : 1 ≤ d) (f : G₁ × G₂ → ℂ) :
    subgroupBoxNorm (fun _ : Fin d ↦ AddMonoidHom.range (AddMonoidHom.inl G₁ G₂)) f ^ (2 ^ d) =
      𝔼 x₂ : G₂, gowersNorm d (fun x₁ ↦ f (x₁, x₂)) ^ (2 ^ d) := by
  simp_rw [range_inl_eq_prod_top_bot]
  exact subgroupBoxNorm_prod_top_bot_pow hd f
end ProductGroupFibers
end AddCommGroup

namespace ZMod
open AddCommGroup Finset
open scoped BigOperators
/-! ### Concrete Positive and Separation Witnesses on `ZMod 3 × ZMod 3` -/
section Witnesses
private lemma eq_of_pow_four_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 4 = y ^ 4) :
    x = y := by
  have h1 := congr_arg (fun r : ℝ ↦ r ^ ((((4 : ℕ) : ℝ))⁻¹)) h
  rwa [Real.pow_rpow_inv_natCast hx (by decide),
    Real.pow_rpow_inv_natCast hy (by decide)] at h1

private noncomputable def zmodMulChar (N : ℕ) [NeZero N] (a : ZMod N) : AddChar (ZMod N) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.mulLeft a)

private lemma zmodMulChar_apply {N : ℕ} [NeZero N] (a x : ZMod N) :
    zmodMulChar N a x = (ZMod.stdAddChar (a * x) : ℂ) := rfl

/-- Concrete directional separation witness on `ZMod 3 × ZMod 3` via the lifted quadratic Gauss
phase $f(x_1, x_2) = \mathrm{quadGaussPhase}\,3\,x_1$: the horizontal $U^2$ box norm equals
$3^{-1/4}$, strictly below the vertical $U^2$ box norm $1$. -/
theorem exists_subgroupBoxNorm_quadGauss_separation_zmod_three :
    ∃ (f : ZMod 3 × ZMod 3 → ℂ),
      let H₁ : AddSubgroup (ZMod 3 × ZMod 3) := AddMonoidHom.range (AddMonoidHom.inl _ _)
      let H₂ : AddSubgroup (ZMod 3 × ZMod 3) := AddMonoidHom.range (AddMonoidHom.inr _ _)
      (∀ p, ‖f p‖ = 1) ∧
      gowersNorm 2 f = (3 : ℝ) ^ (-(1 : ℝ) / 4) ∧
      subgroupBoxNorm (fun _ : Fin 2 ↦ H₁) f = (3 : ℝ) ^ (-(1 : ℝ) / 4) ∧
      subgroupBoxNorm (fun _ : Fin 2 ↦ H₂) f = 1 ∧
      subgroupBoxNorm (fun _ : Fin 2 ↦ H₁) f < subgroupBoxNorm (fun _ : Fin 2 ↦ H₂) f ∧
      gowersNorm 2 f < subgroupBoxNorm (fun _ : Fin 2 ↦ H₂) f := by
  let f : ZMod 3 × ZMod 3 → ℂ := fun p ↦ quadGaussPhase 3 p.1
  let H₁ : AddSubgroup (ZMod 3 × ZMod 3) := AddMonoidHom.range (AddMonoidHom.inl _ _)
  let H₂ : AddSubgroup (ZMod 3 × ZMod 3) := AddMonoidHom.range (AddMonoidHom.inr _ _)
  refine ⟨f, ?_⟩
  have hnorm (p : ZMod 3 × ZMod 3) : ‖f p‖ = 1 := norm_quadGaussPhase 3 p.1
  have hH₁_pow : subgroupBoxNorm (fun _ : Fin 2 ↦ H₁) f ^ 4 =
      ((3 : ℝ) ^ (-(1 : ℝ) / 4)) ^ 4 := by
    have h4 : subgroupBoxNorm (fun _ : Fin 2 ↦ H₁) f ^ (2 ^ 2) =
        𝔼 _x₂ : ZMod 3, gowersNorm 2 (quadGaussPhase 3) ^ (2 ^ 2) :=
      subgroupBoxNorm_range_inl_pow (by decide : 1 ≤ 2) f
    simpa [gowersNorm_two_quadGaussPhase (by decide : Odd 3),
      Finset.expect_const univ_nonempty] using h4
  have hH₁ : subgroupBoxNorm (fun _ : Fin 2 ↦ H₁) f = (3 : ℝ) ^ (-(1 : ℝ) / 4) :=
    eq_of_pow_four_eq (subgroupBoxNorm_nonneg (by decide : 1 ≤ 2) _ f) (by positivity) hH₁_pow
  have hH₂_pow : subgroupBoxNorm (fun _ : Fin 2 ↦ H₂) f ^ 4 = 1 ^ 4 := by
    have h4 : subgroupBoxNorm (fun _ : Fin 2 ↦ H₂) f ^ (2 ^ 2) =
        𝔼 x₁ : ZMod 3, gowersNorm 2 (fun x₂ : ZMod 3 ↦ f (x₁, x₂)) ^ (2 ^ 2) :=
      subgroupBoxNorm_range_inr_pow (by decide : 1 ≤ 2) f
    have hconst (x₁ : ZMod 3) : gowersNorm 2 (fun x₂ : ZMod 3 ↦ f (x₁, x₂)) = 1 := by
      have hsm := gowersNorm_smul (G := ZMod 3) (by decide : 1 ≤ 2) (quadGaussPhase 3 x₁)
        (1 : ZMod 3 → ℂ)
      rw [show (fun x₂ : ZMod 3 ↦ f (x₁, x₂)) = quadGaussPhase 3 x₁ • (1 : ZMod 3 → ℂ)
        from funext fun _ ↦ (mul_one _).symm, hsm, norm_quadGaussPhase, gowersNorm_one_const,
        mul_one]
    rw [show (2 ^ 2 : ℕ) = 4 by rfl] at h4
    simp_rw [hconst, one_pow, Finset.expect_const univ_nonempty] at h4
    simpa using h4
  have hH₂ : subgroupBoxNorm (fun _ : Fin 2 ↦ H₂) f = 1 :=
    eq_of_pow_four_eq (subgroupBoxNorm_nonneg (by decide : 1 ≤ 2) _ f) zero_le_one hH₂_pow
  have hg2_pow : gowersNorm 2 f ^ 4 = ((3 : ℝ) ^ (-(1 : ℝ) / 4)) ^ 4 := by
    have hdiag : gowersBoxDiag 2 f = gowersBoxDiag 2 (quadGaussPhase 3) := by
      rw [gowersBoxDiag_def, gowersBoxInner_def, gowersBoxDiag_def, gowersBoxInner_def]
      dsimp only [f]
      rw [← Finset.univ_product_univ, Finset.expect_product, expect_comm]
      have hfst (x₂ : ZMod 3) :
          (𝔼 x₁ : ZMod 3, 𝔼 h : (Fin 2 → ZMod 3 × ZMod 3),
            ∏ ω : (Fin 2 → Bool),
              parityConj (cubeWeight ω) (quadGaussPhase 3 ((x₁, x₂) + cubeShift ω h).1)) =
            𝔼 x₁ : ZMod 3, 𝔼 h₁ : (Fin 2 → ZMod 3), ∏ ω : (Fin 2 → Bool),
              parityConj (cubeWeight ω) (quadGaussPhase 3 (x₁ + cubeShift ω h₁)) := by
        refine Finset.expect_congr rfl fun x₁ _ ↦ ?_
        let e : (Fin 2 → ZMod 3 × ZMod 3) ≃ (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3) :=
          ⟨fun h ↦ (fun i ↦ (h i).1, fun i ↦ (h i).2),
           fun p i ↦ (p.1 i, p.2 i), fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [← Fintype.expect_equiv e.symm
          (fun p : (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3) ↦ ∏ ω : (Fin 2 → Bool),
            parityConj (cubeWeight ω) (quadGaussPhase 3 (x₁ + cubeShift ω p.1)))
          (fun h : Fin 2 → ZMod 3 × ZMod 3 ↦ ∏ ω : (Fin 2 → Bool),
            parityConj (cubeWeight ω) (quadGaussPhase 3 ((x₁, x₂) + cubeShift ω h).1))
          (fun p ↦ by
            refine Finset.prod_congr rfl fun ω _ ↦ ?_
            have h1 : ((x₁, x₂) + cubeShift ω (e.symm p)).1 = x₁ + cubeShift ω p.1 := by
              simp only [cubeShift_def, Prod.fst_add, Prod.fst_sum]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> rfl
            rw [h1])]
        rw [← Finset.univ_product_univ, Finset.expect_product, expect_comm]
        exact Fintype.expect_const _
      simp_rw [hfst]
      exact Fintype.expect_const _
    have hp := gowersNorm_pow_two_pow (by decide : 1 ≤ 2) f
    have hq := gowersNorm_pow_two_pow (by decide : 1 ≤ 2) (quadGaussPhase 3)
    rw [show (2 ^ 2 : ℕ) = 4 by rfl] at hp hq
    rw [hp, hdiag, ← hq, gowersNorm_two_quadGaussPhase (by decide : Odd 3)]
    norm_num
  have hg2 : gowersNorm 2 f = (3 : ℝ) ^ (-(1 : ℝ) / 4) :=
    eq_of_pow_four_eq (gowersNorm_nonneg (by decide : 1 ≤ 2) f) (by positivity) hg2_pow
  have hlt : (3 : ℝ) ^ (-(1 : ℝ) / 4) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  exact ⟨hnorm, hg2, hH₁, hH₂, by linarith, by linarith⟩

/-- Concrete mixed-vs-pure subgroup box norm separation witness on `ZMod 3 × ZMod 3` via the
bilinear character $g(x_1, x_2) = e_3(x_1 x_2)$: both pure coordinate $U^2$ box norms equal $1$,
the mixed subgroup box norm $\|g\|_{\square(![H_1, H_2])} = 3^{-1/4}$, and the global $U^2$ norm
equals $3^{-1/2}$. -/
theorem exists_subgroupBoxNorm_bilinear_separation_zmod_three :
    ∃ (g : ZMod 3 × ZMod 3 → ℂ),
      let H₁ : AddSubgroup (ZMod 3 × ZMod 3) := AddMonoidHom.range (AddMonoidHom.inl _ _)
      let H₂ : AddSubgroup (ZMod 3 × ZMod 3) := AddMonoidHom.range (AddMonoidHom.inr _ _)
      (∀ p, ‖g p‖ = 1) ∧
      gowersNorm 2 g = (3 : ℝ) ^ (-(1 : ℝ) / 2) ∧
      subgroupBoxNorm ![H₁, H₂] g = (3 : ℝ) ^ (-(1 : ℝ) / 4) ∧
      subgroupBoxNorm (fun _ : Fin 2 ↦ H₁) g = 1 ∧
      subgroupBoxNorm (fun _ : Fin 2 ↦ H₂) g = 1 ∧
      gowersNorm 2 g < subgroupBoxNorm ![H₁, H₂] g ∧
      subgroupBoxNorm ![H₁, H₂] g < subgroupBoxNorm (fun _ : Fin 2 ↦ H₁) g := by
  classical
  let g : ZMod 3 × ZMod 3 → ℂ := fun p ↦ (ZMod.stdAddChar (p.1 * p.2) : ℂ)
  let H₁ : AddSubgroup (ZMod 3 × ZMod 3) := AddMonoidHom.range (AddMonoidHom.inl _ _)
  let H₂ : AddSubgroup (ZMod 3 × ZMod 3) := AddMonoidHom.range (AddMonoidHom.inr _ _)
  refine ⟨g, ?_⟩
  have hnorm (p : ZMod 3 × ZMod 3) : ‖g p‖ = 1 := AddChar.norm_apply _ _
  have hchar₁ (x₂ : ZMod 3) :
      (fun x₁ : ZMod 3 ↦ g (x₁, x₂)) = ⇑(zmodMulChar 3 x₂) := by
    ext x₁; simp [g, zmodMulChar_apply, mul_comm]
  have hchar₂ (x₁ : ZMod 3) :
      (fun x₂ : ZMod 3 ↦ g (x₁, x₂)) = ⇑(zmodMulChar 3 x₁) := by
    ext x₂; rfl
  have hH₁ : subgroupBoxNorm (fun _ : Fin 2 ↦ H₁) g = 1 := by
    have h4 : subgroupBoxNorm (fun _ : Fin 2 ↦ H₁) g ^ 4 = 1 ^ 4 := by
      have hpow := subgroupBoxNorm_range_inl_pow (by decide : 1 ≤ 2) g
      simpa [hchar₁, AddChar.gowersNorm_two_char, Finset.expect_const univ_nonempty] using hpow
    exact eq_of_pow_four_eq (subgroupBoxNorm_nonneg (by decide : 1 ≤ 2) _ g) zero_le_one h4
  have hH₂ : subgroupBoxNorm (fun _ : Fin 2 ↦ H₂) g = 1 := by
    have h4 : subgroupBoxNorm (fun _ : Fin 2 ↦ H₂) g ^ 4 = 1 ^ 4 := by
      have hpow := subgroupBoxNorm_range_inr_pow (by decide : 1 ≤ 2) g
      simpa [hchar₂, AddChar.gowersNorm_two_char, Finset.expect_const univ_nonempty] using hpow
    exact eq_of_pow_four_eq (subgroupBoxNorm_nonneg (by decide : 1 ≤ 2) _ g) zero_le_one h4
  have horth (a : ZMod 3) :
      (𝔼 b : ZMod 3, (ZMod.stdAddChar (a * b) : ℂ)) = if a = 0 then 1 else 0 := by
    rw [Fintype.expect_eq_sum_div_card, ZMod.card]
    by_cases ha : a = 0
    · simp [ha]
    · have hsum : (∑ b : ZMod 3, (ZMod.stdAddChar (a * b) : ℂ)) = 0 := by
        simpa [mul_comm] using
          AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 3 ha)
      simp [ha, hsum]
  have hmixed_pow : subgroupBoxNorm ![H₁, H₂] g ^ 4 = (1 : ℝ) / 3 := by
    rw [subgroupBoxNorm_two_pow_four_eq_expect]
    let e₁ : H₁ ≃ ZMod 3 :=
      ⟨fun h ↦ (h : ZMod 3 × ZMod 3).1,
       fun a ↦ ⟨(a, 0), AddMonoidHom.mem_range.mpr ⟨a, rfl⟩⟩,
       fun h ↦ Subtype.ext (by
         obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.mp h.property
         ext <;> simp [← ha]),
       fun _ ↦ rfl⟩
    let e₂ : H₂ ≃ ZMod 3 :=
      ⟨fun h ↦ (h : ZMod 3 × ZMod 3).2,
       fun b ↦ ⟨(0, b), AddMonoidHom.mem_range.mpr ⟨b, rfl⟩⟩,
       fun h ↦ Subtype.ext (by
         obtain ⟨b, hb⟩ := AddMonoidHom.mem_range.mp h.property
         ext <;> simp [← hb]),
       fun _ ↦ rfl⟩
    have hexp : (𝔼 x : ZMod 3 × ZMod 3, 𝔼 h₁ : H₁, 𝔼 h₂ : H₂,
        g (x + (h₁ : ZMod 3 × ZMod 3) + (h₂ : ZMod 3 × ZMod 3)) *
          starRingEnd ℂ (g (x + (h₁ : ZMod 3 × ZMod 3))) *
          starRingEnd ℂ (g (x + (h₂ : ZMod 3 × ZMod 3))) * g x) = (1 : ℂ) / 3 := by
      have hterm (x : ZMod 3 × ZMod 3) (h₁ : H₁) (h₂ : H₂) :
          g (x + (h₁ : ZMod 3 × ZMod 3) + (h₂ : ZMod 3 × ZMod 3)) *
            starRingEnd ℂ (g (x + (h₁ : ZMod 3 × ZMod 3))) *
            starRingEnd ℂ (g (x + (h₂ : ZMod 3 × ZMod 3))) * g x =
            ZMod.stdAddChar (e₁ h₁ * e₂ h₂) := by
        have hsnd : (h₁ : ZMod 3 × ZMod 3).2 = 0 := by
          obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.mp h₁.property
          simp [← ha]
        have hfst : (h₂ : ZMod 3 × ZMod 3).1 = 0 := by
          obtain ⟨b, hb⟩ := AddMonoidHom.mem_range.mp h₂.property
          simp [← hb]
        simp only [g, e₁, e₂, Equiv.coe_fn_mk, ← AddChar.inv_apply_eq_conj,
          ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul, Prod.fst_add, Prod.snd_add,
          hsnd, hfst, add_zero]
        congr 1
        ring
      simp_rw [hterm]
      rw [Finset.expect_const univ_nonempty]
      rw [Fintype.expect_equiv e₁ _ (fun a ↦ 𝔼 h₂ : H₂, ZMod.stdAddChar (a * e₂ h₂)) (fun _ ↦ rfl)]
      simp_rw [fun a : ZMod 3 ↦ Fintype.expect_equiv e₂
        (fun h₂ ↦ (ZMod.stdAddChar (a * e₂ h₂) : ℂ))
        (fun b ↦ (ZMod.stdAddChar (a * b) : ℂ)) (fun _ ↦ rfl), horth]
      rw [Fintype.expect_eq_sum_div_card, ZMod.card, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ (0 : ZMod 3))]
      norm_num
    rw [hexp]
    norm_num
  have hmixed : subgroupBoxNorm ![H₁, H₂] g = (3 : ℝ) ^ (-(1 : ℝ) / 4) := by
    have h4 : subgroupBoxNorm ![H₁, H₂] g ^ 4 = ((3 : ℝ) ^ (-(1 : ℝ) / 4)) ^ 4 := by
      rw [hmixed_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num [Real.rpow_neg]
    exact eq_of_pow_four_eq (subgroupBoxNorm_nonneg (by decide : 1 ≤ 2) _ g) (by positivity) h4
  have hg2_pow : gowersNorm 2 g ^ 4 = (1 : ℝ) / 9 := by
    rw [gowersNorm_two_pow_four_eq_expect]
    have hmul (t : ZMod 3 × ZMod 3) :
        ‖𝔼 x : ZMod 3 × ZMod 3, mulDeriv t g x‖ ^ 2 =
          if t = 0 then (1 : ℝ) else 0 := by
      have hm (x : ZMod 3 × ZMod 3) : mulDeriv t g x =
          ZMod.stdAddChar (t.1 * t.2) *
            (ZMod.stdAddChar (t.2 * x.1) * ZMod.stdAddChar (t.1 * x.2)) := by
        simp only [mulDeriv_apply, g, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv,
          ← AddChar.map_add_eq_mul, Prod.fst_add, Prod.snd_add]
        congr 1
        ring
      simp_rw [hm, ← Finset.mul_expect, ← Finset.univ_product_univ, Finset.expect_product,
        ← Finset.mul_expect, ← Finset.expect_mul, horth, norm_mul, AddChar.norm_apply, one_mul]
      by_cases ht : t = 0
      · subst ht; simp
      · by_cases h1 : t.1 = 0 <;> by_cases h2 : t.2 = 0
        · exact absurd (Prod.ext h1 h2) ht
        · simp [ht, h1, h2]
        · simp [ht, h1, h2]
        · simp [ht, h1, h2]
    simp_rw [hmul, Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ (0 : ZMod 3 × ZMod 3)), Fintype.card_prod, ZMod.card]
    norm_num
  have hg2 : gowersNorm 2 g = (3 : ℝ) ^ (-(1 : ℝ) / 2) := by
    have h4 : gowersNorm 2 g ^ 4 = ((3 : ℝ) ^ (-(1 : ℝ) / 2)) ^ 4 := by
      rw [hg2_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num [Real.rpow_neg]
    exact eq_of_pow_four_eq (gowersNorm_nonneg (by decide : 1 ≤ 2) g) (by positivity) h4
  have hlt1 : (3 : ℝ) ^ (-(1 : ℝ) / 2) < (3 : ℝ) ^ (-(1 : ℝ) / 4) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hlt2 : (3 : ℝ) ^ (-(1 : ℝ) / 4) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  exact ⟨hnorm, hg2, hmixed, hH₁, hH₂, by linarith, by linarith⟩
end Witnesses
end ZMod

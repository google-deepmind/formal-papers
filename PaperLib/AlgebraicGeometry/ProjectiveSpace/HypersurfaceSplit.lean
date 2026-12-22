module

public import PaperLib.LinearAlgebra.Projectivization.ZeroLocus
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Smooth Projective Hypersurfaces and Katsura–Shioda Splittings

Field-polymorphic projective hypersurface zero loci, Jacobian smoothness, Fermat hypersurfaces,
Fermat cones, disjoint-variable hypersurface splittings, and the Katsura–Shioda codimension-2
rational map with its explicit incidence blowup resolution, open-slice dominance, global
surjectivity, field-generic degree-1 zero-summand counterexample, and exact binary root count.

## Main declarations

- **Locus, Euler identity, smoothness, Fermat forms**: `MvPolynomial.hypersurfaceLocus`,
  `MvPolynomial.hypersurfaceLocus_eq_complexProjectiveZeroLocus`,
  `MvPolynomial.IsSmoothHypersurfaceForm`, `MvPolynomial.eval_euler_identity`,
  `MvPolynomial.isSmoothHypersurfaceForm_iff_forall_exists_pderiv_ne_zero`,
  `MvPolynomial.fermatPoly`, `MvPolynomial.isSmoothHypersurfaceForm_fermatPoly`.
- **Fermat cones & split hypersurfaces**: `MvPolynomial.fermatConePoly`,
  `MvPolynomial.splitHypersurfacePoly`, `MvPolynomial.fermatConeFinPoly`,
  `MvPolynomial.splitHypersurfaceFinPoly`,
  `MvPolynomial.isSmoothHypersurfaceForm_fermatConePoly_iff`,
  `MvPolynomial.isSmoothHypersurfaceForm_splitHypersurfacePoly_iff`,
  `MvPolynomial.isSmoothHypersurfaceForm_fermatConeFinPoly_iff`,
  `MvPolynomial.isSmoothHypersurfaceForm_splitHypersurfaceFinPoly_iff`.
- **Katsura–Shioda resolution**: `MvPolynomial.exists_pow_eq_neg_one`,
  `MvPolynomial.shiodaFinCenter`, `MvPolynomial.shiodaFinCenterEquiv`,
  `MvPolynomial.shiodaFinDomain`, `MvPolynomial.shiodaFinRationalMap`,
  `MvPolynomial.shiodaFinOpenSlice`, `MvPolynomial.shiodaFinOpenSlice_subset_range`,
  `MvPolynomial.shiodaFinOpenSlice_nonempty`, `MvPolynomial.shiodaFinBlowupLocus`,
  `MvPolynomial.ShiodaFinBlowup`, `MvPolynomial.shiodaFinBlowdown`,
  `MvPolynomial.shiodaFinResolvedMap`, `MvPolynomial.shiodaFinBlowdownComplEquiv`,
  `MvPolynomial.shiodaFinFiberEquiv`, `MvPolynomial.shiodaFinResolvedMap_surjective`.
- **Counterexample, binary root count & witnesses**:
  `MvPolynomial.shiodaFin_degree_one_counterexample`,
  `MvPolynomial.finite_hypersurfaceLocus_of_isSmoothHypersurfaceForm_fin_two`,
  `MvPolynomial.natCard_hypersurfaceLocus_of_isSmoothHypersurfaceForm_fin_two`,
  `MvPolynomial.exists_isSmoothHypersurfaceForm_and_not_rat`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace MvPolynomial

/-! ### Part 1: Projective hypersurface zero locus, Euler identity, smoothness, and Fermat forms -/

section HypersurfaceLocus
variable {K κ : Type*} [Field K]

/-- Projective hypersurface locus `V_+(f) ⊆ ℙ K (κ → K)` via `Projectivization.zeroLocus`. -/
def hypersurfaceLocus (f : MvPolynomial κ K) : Set (ℙ K (κ → K)) :=
  Projectivization.zeroLocus (fun _ : Unit ↦ f)

/-- Definitional unfolding of `MvPolynomial.hypersurfaceLocus`. -/
theorem hypersurfaceLocus_def (f : MvPolynomial κ K) :
    f.hypersurfaceLocus = Projectivization.zeroLocus (fun _ : Unit ↦ f) := by rfl

/-- Membership characterization of `MvPolynomial.hypersurfaceLocus`. -/
@[simp, grind =]
theorem mem_hypersurfaceLocus_iff {f : MvPolynomial κ K} {p : ℙ K (κ → K)} :
    p ∈ f.hypersurfaceLocus ↔ ∀ v ∈ p.submodule, eval v f = 0 := by
  simp only [hypersurfaceLocus_def, Projectivization.mem_zeroLocus_iff, Unique.forall_iff]

/-- Homogeneous-coordinate membership criterion for `MvPolynomial.hypersurfaceLocus`. -/
theorem mk_mem_hypersurfaceLocus_iff {d : ℕ} {f : MvPolynomial κ K} (hf : f.IsHomogeneous d)
    (v : κ → K) (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ f.hypersurfaceLocus ↔ eval v f = 0 := by
  rw [hypersurfaceLocus_def,
    Projectivization.mk_mem_zeroLocus_iff (d := fun _ : Unit ↦ d) (fun _ ↦ hf)]
  exact Unique.forall_iff

/-- Representative evaluation criterion for `MvPolynomial.hypersurfaceLocus`. -/
theorem mem_hypersurfaceLocus_iff_eval_rep {d : ℕ} {f : MvPolynomial κ K}
    (hf : f.IsHomogeneous d) (p : ℙ K (κ → K)) :
    p ∈ f.hypersurfaceLocus ↔ eval p.rep f = 0 := by
  conv_lhs => rw [← p.mk_rep]
  exact mk_mem_hypersurfaceLocus_iff hf p.rep p.rep_ne_zero

/-- Over `ℂ` on `Fin N`, `hypersurfaceLocus` agrees with `TauCeti.complexProjectiveZeroLocus`. -/
theorem hypersurfaceLocus_eq_complexProjectiveZeroLocus {N : ℕ} (f : MvPolynomial (Fin N) ℂ) :
    f.hypersurfaceLocus = TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ f) :=
  Projectivization.zeroLocus_eq_complexProjectiveZeroLocus (fun _ : Unit ↦ f)
end HypersurfaceLocus

section EulerAndSmoothness
/-- Evaluated Euler identity over any commutative semiring `R`:
`∑ i, v i * eval v (pderiv i f) = (d : R) * eval v f` whenever `f.IsHomogeneous d`. -/
theorem eval_euler_identity {R κ : Type*} [CommSemiring R] [Fintype κ] {d : ℕ}
    {f : MvPolynomial κ R} (hf : f.IsHomogeneous d) (v : κ → R) :
    ∑ i : κ, v i * eval v (pderiv i f) = (d : R) * eval v f := by
  simpa [map_sum, map_mul, eval_X, nsmul_eq_mul] using congrArg (eval v) hf.sum_X_mul_pderiv

variable {K κ : Type*} [Field K]

/-- `f : MvPolynomial κ K` cuts out a *smooth projective hypersurface* of degree `d` if `f` is
homogeneous of degree `d` and some `pderiv i f` is nonzero at every nonzero zero `v` of `f`. -/
def IsSmoothHypersurfaceForm (d : ℕ) (f : MvPolynomial κ K) : Prop :=
  f.IsHomogeneous d ∧ ∀ v : κ → K, v ≠ 0 → eval v f = 0 → ∃ i : κ, eval v (pderiv i f) ≠ 0

/-- Definitional unfolding of `MvPolynomial.IsSmoothHypersurfaceForm`. -/
theorem isSmoothHypersurfaceForm_def (d : ℕ) (f : MvPolynomial κ K) :
    IsSmoothHypersurfaceForm d f = (f.IsHomogeneous d ∧
      ∀ v : κ → K, v ≠ 0 → eval v f = 0 → ∃ i : κ, eval v (pderiv i f) ≠ 0) := by rfl

/-- Unfolding equivalence for `MvPolynomial.IsSmoothHypersurfaceForm`. -/
@[simp, grind =]
theorem isSmoothHypersurfaceForm_iff {d : ℕ} {f : MvPolynomial κ K} :
    IsSmoothHypersurfaceForm d f ↔ f.IsHomogeneous d ∧
      ∀ v : κ → K, v ≠ 0 → eval v f = 0 → ∃ i : κ, eval v (pderiv i f) ≠ 0 := by rfl

/-- Degree-`d` homogeneity projection of `IsSmoothHypersurfaceForm`. -/
theorem IsSmoothHypersurfaceForm.isHomogeneous {d : ℕ} {f : MvPolynomial κ K}
    (hf : IsSmoothHypersurfaceForm d f) : f.IsHomogeneous d := hf.1

/-- Nonvanishing-gradient projection of `IsSmoothHypersurfaceForm`. -/
theorem IsSmoothHypersurfaceForm.exists_pderiv_ne_zero {d : ℕ} {f : MvPolynomial κ K}
    (hf : IsSmoothHypersurfaceForm d f) {v : κ → K} (hv : v ≠ 0) (hfv : eval v f = 0) :
    ∃ i : κ, eval v (pderiv i f) ≠ 0 := hf.2 v hv hfv

/-- Over nonempty `κ`, a smooth projective hypersurface equation cannot be identically zero. -/
theorem IsSmoothHypersurfaceForm.ne_zero [Nonempty κ] {d : ℕ} {f : MvPolynomial κ K}
    (hf : IsSmoothHypersurfaceForm d f) : f ≠ 0 := by
  rintro rfl; obtain ⟨i₀⟩ := ‹Nonempty κ›
  obtain ⟨i, hi⟩ := hf.exists_pderiv_ne_zero
    (fun h ↦ one_ne_zero (congrFun h i₀) : (fun _ : κ ↦ (1 : K)) ≠ 0) (map_zero _)
  exact hi (by simp)

/-- Smoothness is invariant under coordinate reindexing along `e : κ ≃ κ'`. -/
theorem IsSmoothHypersurfaceForm.rename_iff {κ' : Type*} (e : κ ≃ κ') {d : ℕ}
    {f : MvPolynomial κ K} :
    IsSmoothHypersurfaceForm d (rename e f) ↔ IsSmoothHypersurfaceForm d f := by
  have hpderiv (w : κ' → K) (j : κ') :
      eval w (pderiv j (rename e f)) = eval (w ∘ e) (pderiv (e.symm j) f) := by
    conv_lhs => rw [← e.apply_symm_apply j]
    rw [pderiv_rename e.injective, eval_rename]
  simp only [isSmoothHypersurfaceForm_iff, IsHomogeneous.rename_isHomogeneous_iff e.injective]
  refine and_congr_right fun _ ↦ ⟨fun h v hv hfv ↦ ?_, fun h w hw hfw ↦ ?_⟩
  · have hcomp : (v ∘ e.symm) ∘ e = v := _root_.funext fun i ↦ by simp
    obtain ⟨j, hj⟩ := h (v ∘ e.symm)
      (fun h0 ↦ hv <| _root_.funext fun i ↦ by simpa using congrFun h0 (e i))
      (by rwa [eval_rename, hcomp])
    exact ⟨e.symm j, by rwa [hpderiv, hcomp] at hj⟩
  · obtain ⟨i, hi⟩ := h (w ∘ e)
      (fun h0 ↦ hw <| _root_.funext fun j ↦ by simpa using congrFun h0 (e.symm j))
      (by rwa [eval_rename] at hfw)
    exact ⟨e i, by simpa [hpderiv] using hi⟩

/-- Over finite `κ` with `(d : K) ≠ 0`, smoothness is equivalent to degree-`d` homogeneity plus
nonvanishing of the gradient at every nonzero `v : κ → K`. -/
theorem isSmoothHypersurfaceForm_iff_forall_exists_pderiv_ne_zero [Finite κ] {d : ℕ}
    (hd : (d : K) ≠ 0) {f : MvPolynomial κ K} :
    IsSmoothHypersurfaceForm d f ↔ f.IsHomogeneous d ∧
      ∀ v : κ → K, v ≠ 0 → ∃ i : κ, eval v (pderiv i f) ≠ 0 := by
  have := Fintype.ofFinite κ
  refine ⟨fun hf ↦ ⟨hf.1, fun v hv ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun v hv _ ↦ h2 v hv⟩⟩
  by_contra hall; push Not at hall
  have heul := eval_euler_identity hf.1 v
  simp only [hall, mul_zero, Finset.sum_const_zero] at heul
  obtain ⟨i, hi⟩ := hf.exists_pderiv_ne_zero hv ((mul_eq_zero.mp heul.symm).resolve_left hd)
  exact hi (hall i)

private theorem eval_zero_of_isHomogeneous {R σ : Type*} [CommSemiring R] {d : ℕ}
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) (hd : d ≠ 0) : eval 0 f = 0 := by
  simpa [zero_pow hd] using hf.eval_smul (0 : R) (0 : σ → R)

/-- Every nonzero homogeneous linear form (`d = 1`) is smooth over any field `K`. -/
theorem isSmoothHypersurfaceForm_of_isHomogeneous_one {f : MvPolynomial κ K}
    (hf : f.IsHomogeneous 1) (hne : f ≠ 0) : IsSmoothHypersurfaceForm 1 f := by
  classical
  refine ⟨hf, fun v _ _ ↦ ?_⟩
  obtain ⟨s, hs⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hne)
  have hsum : ∑ j ∈ s.support, s j = 1 := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hf (mem_support_iff.mp hs)
  obtain ⟨i, hi_mem, hi_pos⟩ : ∃ i ∈ s.support, 0 < s i := by
    by_contra hno; push Not at hno
    have := Finset.sum_eq_zero fun j hj ↦ Nat.eq_zero_of_le_zero (hno j hj); omega
  have hs_eq : s = Finsupp.single i 1 := by
    ext j; by_cases hji : j = i
    · subst hji
      have := Finset.single_le_sum (f := fun x ↦ s x) (fun _ _ ↦ Nat.zero_le _) hi_mem
      simp only [Finsupp.single_eq_same]; omega
    · simp only [Finsupp.single_eq_of_ne hji]; by_contra hpos
      have := (Finset.sum_pair (f := fun x ↦ s x) (Ne.symm hji)).symm.trans_le
        (Finset.sum_le_sum_of_subset fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hi_mem
          · rw [Finset.mem_singleton.mp hx]; exact Finsupp.mem_support_iff.mpr hpos)
      have : 0 < s j := Nat.pos_of_ne_zero hpos; omega
  have hp_eq : pderiv i f = C ((pderiv i f).coeff 0) := by
    have hc : (pderiv i f).IsHomogeneous 0 := by simpa using hf.pderiv (i := i)
    rwa [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hc
  refine ⟨i, ?_⟩
  rw [hp_eq, eval_C, coeff_pderiv, zero_add]
  simp only [FunLike.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add, mul_one, ← hs_eq]
  exact mem_support_iff.mp hs
end EulerAndSmoothness

section FermatPoly
variable {R : Type*} [CommSemiring R]

/-- The degree-`d` Fermat polynomial `∑ i : Fin n, (X i) ^ d` in `MvPolynomial (Fin n) R`. -/
noncomputable def fermatPoly (d n : ℕ) : MvPolynomial (Fin n) R :=
  ∑ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ d

/-- Definitional unfolding of `MvPolynomial.fermatPoly`. -/
theorem fermatPoly_def (d n : ℕ) :
    fermatPoly (R := R) d n = ∑ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ d := by rfl

/-- Evaluation of the Fermat polynomial `fermatPoly d n` at `v`. -/
@[simp, grind =]
theorem eval_fermatPoly (d n : ℕ) (v : Fin n → R) :
    eval v (fermatPoly (R := R) d n) = ∑ i : Fin n, v i ^ d := by simp [fermatPoly_def]

/-- `fermatPoly d n` is homogeneous of degree `d`. -/
theorem isHomogeneous_fermatPoly (d n : ℕ) : (fermatPoly (R := R) d n).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X_pow i d

/-- Partial derivative of `fermatPoly d n` with respect to `i`. -/
@[simp, grind =]
theorem pderiv_fermatPoly (d n : ℕ) (i : Fin n) :
    pderiv i (fermatPoly (R := R) d n) =
      (d : MvPolynomial (Fin n) R) * (X i : MvPolynomial (Fin n) R) ^ (d - 1) := by
  classical
  rw [fermatPoly_def, map_sum, Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X_self, mul_one]
  · intro j _ hji; rw [pderiv_pow, pderiv_X, Pi.single_eq_of_ne hji, mul_zero]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

/-- Over any field `K` with `(d : K) ≠ 0`, `fermatPoly d n` is smooth of degree `d`. -/
theorem isSmoothHypersurfaceForm_fermatPoly {K : Type*} [Field K] {d n : ℕ} (hd : (d : K) ≠ 0) :
    IsSmoothHypersurfaceForm d (fermatPoly (R := K) d n) := by
  refine ⟨isHomogeneous_fermatPoly d n, fun v hv _ ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact ⟨i, by rw [pderiv_fermatPoly, map_mul, map_natCast, map_pow, eval_X]
               exact mul_ne_zero hd (pow_ne_zero _ hi)⟩
end FermatPoly

/-! ### Part 2: Fermat cones and split hypersurfaces -/

section FermatConeAndSplit

section Semiring
variable {R ι ι₁ ι₂ : Type*} [CommSemiring R]

private theorem pderiv_rename_eq_zero_of_not_mem {σ τ : Type*} (f : σ → τ)
    (g : MvPolynomial σ R) {y : τ} (hy : ∀ x, f x ≠ y) : pderiv y (rename f g) = 0 := by
  classical
  exact pderiv_eq_zero_of_notMem_vars fun hmem ↦ by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (vars_rename f g hmem); exact hy x hx

/-- The degree-`d` Fermat cone polynomial `rename some g + (X none) ^ d` over `Option ι`. -/
noncomputable def fermatConePoly (d : ℕ) (g : MvPolynomial ι R) : MvPolynomial (Option ι) R :=
  rename some g + (X none : MvPolynomial (Option ι) R) ^ d

/-- Definitional unfolding of `MvPolynomial.fermatConePoly`. -/
theorem fermatConePoly_def (d : ℕ) (g : MvPolynomial ι R) :
    fermatConePoly d g = rename some g + (X none : MvPolynomial (Option ι) R) ^ d := by rfl

/-- Evaluation of `fermatConePoly d g` at `v : Option ι → R`. -/
@[simp, grind =]
theorem eval_fermatConePoly (d : ℕ) (g : MvPolynomial ι R) (v : Option ι → R) :
    eval v (fermatConePoly d g) = eval (v ∘ some) g + (v none) ^ d := by
  simp [fermatConePoly_def, eval_rename]

/-- Homogeneity of `fermatConePoly d g`. -/
theorem isHomogeneous_fermatConePoly {d : ℕ} {g : MvPolynomial ι R} (hg : g.IsHomogeneous d) :
    (fermatConePoly d g).IsHomogeneous d := hg.rename_isHomogeneous.add (isHomogeneous_X_pow none d)

/-- Partial derivative of `fermatConePoly d g` along an original coordinate `some i`. -/
@[simp, grind =]
theorem pderiv_fermatConePoly_some (d : ℕ) (g : MvPolynomial ι R) (i : ι) :
    pderiv (some i) (fermatConePoly d g) = rename some (pderiv i g) := by
  rw [fermatConePoly_def, map_add, pderiv_rename (Option.some_injective ι), pderiv_pow,
    pderiv_X_of_ne (by simp), mul_zero, add_zero]

/-- Partial derivative of `fermatConePoly d g` along the cone coordinate `none`. -/
@[simp, grind =]
theorem pderiv_fermatConePoly_none (d : ℕ) (g : MvPolynomial ι R) :
    pderiv none (fermatConePoly d g) =
      (d : MvPolynomial (Option ι) R) * (X none : MvPolynomial (Option ι) R) ^ (d - 1) := by
  rw [fermatConePoly_def, map_add, pderiv_rename_eq_zero_of_not_mem some g Option.some_ne_none,
    zero_add, pderiv_pow, pderiv_X_self, mul_one]

/-- Disjoint-variable split hypersurface polynomial `rename Sum.inl g₁ + rename Sum.inr g₂`. -/
noncomputable def splitHypersurfacePoly (g₁ : MvPolynomial ι₁ R)
    (g₂ : MvPolynomial ι₂ R) : MvPolynomial (ι₁ ⊕ ι₂) R :=
  rename Sum.inl g₁ + rename Sum.inr g₂

/-- Definitional unfolding of `MvPolynomial.splitHypersurfacePoly`. -/
theorem splitHypersurfacePoly_def (g₁ : MvPolynomial ι₁ R) (g₂ : MvPolynomial ι₂ R) :
    splitHypersurfacePoly g₁ g₂ = rename Sum.inl g₁ + rename Sum.inr g₂ := by rfl

/-- Evaluation of `splitHypersurfacePoly g₁ g₂` at `v : ι₁ ⊕ ι₂ → R`. -/
@[simp, grind =]
theorem eval_splitHypersurfacePoly (g₁ : MvPolynomial ι₁ R) (g₂ : MvPolynomial ι₂ R)
    (v : ι₁ ⊕ ι₂ → R) :
    eval v (splitHypersurfacePoly g₁ g₂) =
      eval (v ∘ Sum.inl) g₁ + eval (v ∘ Sum.inr) g₂ := by
  simp [splitHypersurfacePoly_def, eval_rename]

/-- Homogeneity of `splitHypersurfacePoly g₁ g₂`. -/
theorem isHomogeneous_splitHypersurfacePoly {d : ℕ} {g₁ : MvPolynomial ι₁ R}
    {g₂ : MvPolynomial ι₂ R} (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d) :
    (splitHypersurfacePoly g₁ g₂).IsHomogeneous d :=
  h₁.rename_isHomogeneous.add h₂.rename_isHomogeneous

/-- Partial derivative of `splitHypersurfacePoly g₁ g₂` along `Sum.inl i`. -/
@[simp, grind =]
theorem pderiv_splitHypersurfacePoly_inl (g₁ : MvPolynomial ι₁ R) (g₂ : MvPolynomial ι₂ R)
    (i : ι₁) :
    pderiv (Sum.inl i) (splitHypersurfacePoly g₁ g₂) = rename Sum.inl (pderiv i g₁) := by
  rw [splitHypersurfacePoly_def, map_add, pderiv_rename Sum.inl_injective,
    pderiv_rename_eq_zero_of_not_mem Sum.inr g₂ (fun _ ↦ Sum.inr_ne_inl), add_zero]

/-- Partial derivative of `splitHypersurfacePoly g₁ g₂` along `Sum.inr j`. -/
@[simp, grind =]
theorem pderiv_splitHypersurfacePoly_inr (g₁ : MvPolynomial ι₁ R) (g₂ : MvPolynomial ι₂ R)
    (j : ι₂) :
    pderiv (Sum.inr j) (splitHypersurfacePoly g₁ g₂) = rename Sum.inr (pderiv j g₂) := by
  rw [splitHypersurfacePoly_def, map_add,
    pderiv_rename_eq_zero_of_not_mem Sum.inl g₁ (fun _ ↦ Sum.inl_ne_inr), zero_add,
    pderiv_rename Sum.inr_injective]
end Semiring

section RingHomogeneity
variable {R ι₁ ι₂ : Type*} [CommRing R] {d : ℕ}
  {g₁ : MvPolynomial ι₁ R} {g₂ : MvPolynomial ι₂ R}

/-- Automatic homogeneity of the right summand in `splitHypersurfacePoly g₁ g₂`. -/
theorem isHomogeneous_right_of_splitHypersurfacePoly (h₁ : g₁.IsHomogeneous d)
    (hsplit : (splitHypersurfacePoly g₁ g₂).IsHomogeneous d) : g₂.IsHomogeneous d :=
  (IsHomogeneous.rename_isHomogeneous_iff Sum.inr_injective).mp <|
    (by rw [splitHypersurfacePoly_def, add_sub_cancel_left] :
      rename Sum.inr g₂ = splitHypersurfacePoly g₁ g₂ - rename Sum.inl g₁) ▸
      hsplit.sub h₁.rename_isHomogeneous

/-- Automatic homogeneity of the left summand in `splitHypersurfacePoly g₁ g₂`. -/
theorem isHomogeneous_left_of_splitHypersurfacePoly (h₂ : g₂.IsHomogeneous d)
    (hsplit : (splitHypersurfacePoly g₁ g₂).IsHomogeneous d) : g₁.IsHomogeneous d :=
  (IsHomogeneous.rename_isHomogeneous_iff Sum.inl_injective).mp <|
    (by rw [splitHypersurfacePoly_def, add_sub_cancel_right] :
      rename Sum.inl g₁ = splitHypersurfacePoly g₁ g₂ - rename Sum.inr g₂) ▸
      hsplit.sub h₂.rename_isHomogeneous
end RingHomogeneity

section SplitSmoothness
variable {K ι ι₁ ι₂ : Type*} [Field K] {d : ℕ} {g : MvPolynomial ι K}
  {g₁ : MvPolynomial ι₁ K} {g₂ : MvPolynomial ι₂ K}

/-- When `(d : K) ≠ 0`, the degree-`d` Fermat cone over a smooth hypersurface is smooth. -/
theorem isSmoothHypersurfaceForm_fermatConePoly (hd : (d : K) ≠ 0)
    (hg : IsSmoothHypersurfaceForm d g) : IsSmoothHypersurfaceForm d (fermatConePoly d g) := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hd Nat.cast_zero
  refine ⟨isHomogeneous_fermatConePoly hg.1, fun v hv hfv ↦ ?_⟩
  by_cases hnone : v none = 0
  · have hsome : v ∘ some ≠ 0 := fun h0 ↦ hv <| _root_.funext fun x ↦ match x with
      | none => hnone | some i => congrFun h0 i
    obtain ⟨i, hi⟩ := hg.exists_pderiv_ne_zero hsome
      (by rwa [eval_fermatConePoly, hnone, zero_pow hd0, add_zero] at hfv)
    exact ⟨some i, by rwa [pderiv_fermatConePoly_some, eval_rename]⟩
  · exact ⟨none, by rw [pderiv_fermatConePoly_none, map_mul, map_natCast, map_pow, eval_X]
                    exact mul_ne_zero hd (pow_ne_zero _ hnone)⟩

/-- For `2 ≤ d` with `(d : K) ≠ 0`, `fermatConePoly d g` is smooth iff `g` is smooth. -/
theorem isSmoothHypersurfaceForm_fermatConePoly_iff (hd2 : 2 ≤ d) (hd : (d : K) ≠ 0) :
    IsSmoothHypersurfaceForm d (fermatConePoly d g) ↔ IsSmoothHypersurfaceForm d g := by
  refine ⟨fun hc ↦ ?_, isSmoothHypersurfaceForm_fermatConePoly hd⟩
  have hgom : g.IsHomogeneous d :=
    (IsHomogeneous.rename_isHomogeneous_iff (Option.some_injective ι)).mp <|
      (by rw [fermatConePoly_def, add_sub_cancel_right] :
        rename some g = fermatConePoly d g - (X none) ^ d) ▸
        hc.1.sub (isHomogeneous_X_pow none d)
  refine ⟨hgom, fun v hv hgv ↦ ?_⟩
  let w : Option ι → K := Option.elim' 0 v
  have hw : w ≠ 0 := fun h0 ↦ hv <| _root_.funext fun i ↦ congrFun h0 (some i)
  have hwc : eval w (fermatConePoly d g) = 0 := by
    rw [eval_fermatConePoly]; change eval v g + (0 : K) ^ d = 0
    rw [hgv, zero_pow (by omega), add_zero]
  obtain ⟨j, hj⟩ := hc.exists_pderiv_ne_zero hw hwc
  cases j with
  | none =>
    rw [pderiv_fermatConePoly_none, map_mul, map_natCast, map_pow, eval_X,
      show w none = 0 from rfl, zero_pow (by omega : d - 1 ≠ 0), mul_zero] at hj
    exact (hj rfl).elim
  | some i => rw [pderiv_fermatConePoly_some, eval_rename] at hj; exact ⟨i, hj⟩

/-- Base smoothness of the left summand for `2 ≤ d`. -/
theorem isSmoothHypersurfaceForm_left_of_splitHypersurfacePoly (hd2 : 2 ≤ d)
    (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d)
    (hsplit : IsSmoothHypersurfaceForm d (splitHypersurfacePoly g₁ g₂)) :
    IsSmoothHypersurfaceForm d g₁ := by
  refine ⟨h₁, fun v₁ hv₁ hgv₁ ↦ ?_⟩
  let w : ι₁ ⊕ ι₂ → K := Sum.elim v₁ 0
  have hw : w ≠ 0 := fun h0 ↦ hv₁ <| _root_.funext fun i ↦ congrFun h0 (Sum.inl i)
  have hw_eval : eval w (splitHypersurfacePoly g₁ g₂) = 0 := by
    rw [eval_splitHypersurfacePoly]; change eval v₁ g₁ + eval 0 g₂ = 0
    rw [hgv₁, eval_zero_of_isHomogeneous h₂ (by omega), add_zero]
  obtain ⟨k, hk⟩ := hsplit.exists_pderiv_ne_zero hw hw_eval
  cases k with
  | inl i => rw [pderiv_splitHypersurfacePoly_inl, eval_rename] at hk; exact ⟨i, hk⟩
  | inr j =>
    rw [pderiv_splitHypersurfacePoly_inr, eval_rename] at hk
    exact (hk (eval_zero_of_isHomogeneous (h₂.pderiv (i := j)) (by omega))).elim

/-- Base smoothness of the right summand for `2 ≤ d`. -/
theorem isSmoothHypersurfaceForm_right_of_splitHypersurfacePoly (hd2 : 2 ≤ d)
    (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d)
    (hsplit : IsSmoothHypersurfaceForm d (splitHypersurfacePoly g₁ g₂)) :
    IsSmoothHypersurfaceForm d g₂ := by
  have hcomm : rename (Equiv.sumComm ι₂ ι₁) (splitHypersurfacePoly g₂ g₁) =
      splitHypersurfacePoly g₁ g₂ := by
    rw [splitHypersurfacePoly_def, splitHypersurfacePoly_def, map_add, rename_rename,
      rename_rename, add_comm]; rfl
  rw [← hcomm, IsSmoothHypersurfaceForm.rename_iff (Equiv.sumComm ι₂ ι₁)] at hsplit
  exact isSmoothHypersurfaceForm_left_of_splitHypersurfacePoly hd2 h₂ h₁ hsplit

/-- Sharp base smoothness of the left summand for all `1 ≤ d` under `g₁ ≠ 0`. -/
theorem isSmoothHypersurfaceForm_left_of_splitHypersurfacePoly_of_ne_zero (hd : 1 ≤ d)
    (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d)
    (hsplit : IsSmoothHypersurfaceForm d (splitHypersurfacePoly g₁ g₂)) (hg₁ : g₁ ≠ 0) :
    IsSmoothHypersurfaceForm d g₁ := by
  by_cases hd1 : d = 1
  · subst hd1; exact isSmoothHypersurfaceForm_of_isHomogeneous_one h₁ hg₁
  · exact isSmoothHypersurfaceForm_left_of_splitHypersurfacePoly (by omega) h₁ h₂ hsplit

/-- Sharp base smoothness of the right summand for all `1 ≤ d` under `g₂ ≠ 0`. -/
theorem isSmoothHypersurfaceForm_right_of_splitHypersurfacePoly_of_ne_zero (hd : 1 ≤ d)
    (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d)
    (hsplit : IsSmoothHypersurfaceForm d (splitHypersurfacePoly g₁ g₂)) (hg₂ : g₂ ≠ 0) :
    IsSmoothHypersurfaceForm d g₂ := by
  by_cases hd1 : d = 1
  · subst hd1; exact isSmoothHypersurfaceForm_of_isHomogeneous_one h₂ hg₂
  · exact isSmoothHypersurfaceForm_right_of_splitHypersurfacePoly (by omega) h₁ h₂ hsplit

/-- Automatic nonvanishing of the left summand for `2 ≤ d` on nonempty `ι₁`. -/
theorem left_ne_zero_of_isSmoothHypersurfaceForm_splitHypersurfacePoly [Nonempty ι₁]
    (hd2 : 2 ≤ d) (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d)
    (hsplit : IsSmoothHypersurfaceForm d (splitHypersurfacePoly g₁ g₂)) : g₁ ≠ 0 :=
  (isSmoothHypersurfaceForm_left_of_splitHypersurfacePoly hd2 h₁ h₂ hsplit).ne_zero

/-- Automatic nonvanishing of the right summand for `2 ≤ d` on nonempty `ι₂`. -/
theorem right_ne_zero_of_isSmoothHypersurfaceForm_splitHypersurfacePoly [Nonempty ι₂]
    (hd2 : 2 ≤ d) (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d)
    (hsplit : IsSmoothHypersurfaceForm d (splitHypersurfacePoly g₁ g₂)) : g₂ ≠ 0 :=
  (isSmoothHypersurfaceForm_right_of_splitHypersurfacePoly hd2 h₁ h₂ hsplit).ne_zero

/-- Combining two smooth degree-`d` hypersurfaces on finite variable sets yields a smooth split
hypersurface when `(d : K) ≠ 0`. -/
theorem isSmoothHypersurfaceForm_splitHypersurfacePoly [Finite ι₁] [Finite ι₂]
    (hd : (d : K) ≠ 0) (h₁ : IsSmoothHypersurfaceForm d g₁)
    (h₂ : IsSmoothHypersurfaceForm d g₂) :
    IsSmoothHypersurfaceForm d (splitHypersurfacePoly g₁ g₂) := by
  rw [isSmoothHypersurfaceForm_iff_forall_exists_pderiv_ne_zero hd] at h₁ h₂ ⊢
  refine ⟨isHomogeneous_splitHypersurfacePoly h₁.1 h₂.1, fun v hv ↦ ?_⟩
  by_cases hv₁ : v ∘ Sum.inl = 0
  · have hv₂ : v ∘ Sum.inr ≠ 0 := fun h0 ↦ hv <| _root_.funext fun x ↦ match x with
      | Sum.inl i => congrFun hv₁ i | Sum.inr j => congrFun h0 j
    obtain ⟨j, hj⟩ := h₂.2 (v ∘ Sum.inr) hv₂
    exact ⟨Sum.inr j, by rwa [pderiv_splitHypersurfacePoly_inr, eval_rename]⟩
  · obtain ⟨i, hi⟩ := h₁.2 (v ∘ Sum.inl) hv₁
    exact ⟨Sum.inl i, by rwa [pderiv_splitHypersurfacePoly_inl, eval_rename]⟩

/-- For `2 ≤ d`, `(d : K) ≠ 0`, and homogeneous `g₁, g₂` on finite variable sets,
`splitHypersurfacePoly g₁ g₂` is smooth iff both `g₁` and `g₂` are smooth. -/
theorem isSmoothHypersurfaceForm_splitHypersurfacePoly_iff [Finite ι₁] [Finite ι₂]
    (hd2 : 2 ≤ d) (hd : (d : K) ≠ 0)
    (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d) :
    IsSmoothHypersurfaceForm d (splitHypersurfacePoly g₁ g₂) ↔
      IsSmoothHypersurfaceForm d g₁ ∧ IsSmoothHypersurfaceForm d g₂ :=
  ⟨fun hs ↦ ⟨isSmoothHypersurfaceForm_left_of_splitHypersurfacePoly hd2 h₁ h₂ hs,
      isSmoothHypersurfaceForm_right_of_splitHypersurfacePoly hd2 h₁ h₂ hs⟩,
   fun ⟨hs₁, hs₂⟩ ↦ isSmoothHypersurfaceForm_splitHypersurfacePoly hd hs₁ hs₂⟩
end SplitSmoothness

section FinSpecializations
private def optionFinEquiv (m : ℕ) : Option (Fin m) ≃ Fin (m + 1) where
  toFun | none => Fin.last m | some i => i.castSucc
  invFun := Fin.lastCases none some
  left_inv | none => by simp | some i => by simp
  right_inv i := by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

section FinSemiring
variable {R : Type*} [CommSemiring R] {m m₁ m₂ : ℕ}

/-- `Fin`-indexed degree-`d` Fermat cone `rename Fin.castSucc g + (X (Fin.last m)) ^ d`. -/
noncomputable def fermatConeFinPoly (d : ℕ) (g : MvPolynomial (Fin m) R) :
    MvPolynomial (Fin (m + 1)) R :=
  rename Fin.castSucc g + (X (Fin.last m) : MvPolynomial (Fin (m + 1)) R) ^ d

/-- Definitional unfolding of `MvPolynomial.fermatConeFinPoly`. -/
theorem fermatConeFinPoly_def (d : ℕ) (g : MvPolynomial (Fin m) R) : fermatConeFinPoly d g =
    rename Fin.castSucc g + (X (Fin.last m) : MvPolynomial (Fin (m + 1)) R) ^ d := by rfl

private theorem rename_optionFinEquiv_fermatConePoly (d : ℕ) (g : MvPolynomial (Fin m) R) :
    rename (optionFinEquiv m) (fermatConePoly d g) = fermatConeFinPoly d g := by
  rw [fermatConePoly_def, fermatConeFinPoly_def, map_add, rename_rename, map_pow, rename_X]; rfl

/-- Evaluation of `fermatConeFinPoly d g` at `v : Fin (m + 1) → R`. -/
@[simp, grind =]
theorem eval_fermatConeFinPoly (d : ℕ) (g : MvPolynomial (Fin m) R) (v : Fin (m + 1) → R) :
    eval v (fermatConeFinPoly d g) = eval (Fin.init v) g + (v (Fin.last m)) ^ d := by
  rw [fermatConeFinPoly_def, map_add, eval_rename, map_pow, eval_X]; rfl

/-- Homogeneity of `fermatConeFinPoly d g`. -/
theorem isHomogeneous_fermatConeFinPoly {d : ℕ} {g : MvPolynomial (Fin m) R}
    (hg : g.IsHomogeneous d) : (fermatConeFinPoly d g).IsHomogeneous d :=
  hg.rename_isHomogeneous.add (isHomogeneous_X_pow (Fin.last m) d)

/-- Partial derivative of `fermatConeFinPoly d g` along `i.castSucc`. -/
@[simp, grind =]
theorem pderiv_fermatConeFinPoly_castSucc (d : ℕ) (g : MvPolynomial (Fin m) R) (i : Fin m) :
    pderiv i.castSucc (fermatConeFinPoly d g) = rename Fin.castSucc (pderiv i g) := by
  rw [fermatConeFinPoly_def, map_add, pderiv_rename (Fin.castSucc_injective m), pderiv_pow,
    pderiv_X_of_ne (Fin.castSucc_ne_last i).symm, mul_zero, add_zero]

/-- Partial derivative of `fermatConeFinPoly d g` along the last coordinate. -/
@[simp, grind =]
theorem pderiv_fermatConeFinPoly_last (d : ℕ) (g : MvPolynomial (Fin m) R) :
    pderiv (Fin.last m) (fermatConeFinPoly d g) = (d : MvPolynomial (Fin (m + 1)) R) *
      (X (Fin.last m) : MvPolynomial (Fin (m + 1)) R) ^ (d - 1) := by
  rw [fermatConeFinPoly_def, map_add,
    pderiv_rename_eq_zero_of_not_mem Fin.castSucc g Fin.castSucc_ne_last,
    zero_add, pderiv_pow, pderiv_X_self, mul_one]

/-- `Fin`-indexed split hypersurface polynomial via `finSumFinEquiv`. -/
noncomputable def splitHypersurfaceFinPoly (g₁ : MvPolynomial (Fin m₁) R)
    (g₂ : MvPolynomial (Fin m₂) R) : MvPolynomial (Fin (m₁ + m₂)) R :=
  rename finSumFinEquiv (splitHypersurfacePoly g₁ g₂)

/-- Definitional unfolding of `MvPolynomial.splitHypersurfaceFinPoly`. -/
theorem splitHypersurfaceFinPoly_def (g₁ : MvPolynomial (Fin m₁) R)
    (g₂ : MvPolynomial (Fin m₂) R) :
    splitHypersurfaceFinPoly g₁ g₂ = rename finSumFinEquiv (splitHypersurfacePoly g₁ g₂) := by rfl

/-- Evaluation of `splitHypersurfaceFinPoly g₁ g₂` at `v : Fin (m₁ + m₂) → R`. -/
@[simp, grind =]
theorem eval_splitHypersurfaceFinPoly (g₁ : MvPolynomial (Fin m₁) R)
    (g₂ : MvPolynomial (Fin m₂) R) (v : Fin (m₁ + m₂) → R) :
    eval v (splitHypersurfaceFinPoly g₁ g₂) =
      eval (fun i ↦ v (Fin.castAdd m₂ i)) g₁ + eval (fun j ↦ v (Fin.natAdd m₁ j)) g₂ := by
  rw [splitHypersurfaceFinPoly_def, eval_rename, eval_splitHypersurfacePoly]; rfl

/-- Evaluation of `splitHypersurfaceFinPoly g₁ g₂` on concatenated vectors `Fin.append v₁ v₂`. -/
theorem eval_append_splitHypersurfaceFinPoly (g₁ : MvPolynomial (Fin m₁) R)
    (g₂ : MvPolynomial (Fin m₂) R) (v₁ : Fin m₁ → R) (v₂ : Fin m₂ → R) :
    eval (Fin.append v₁ v₂) (splitHypersurfaceFinPoly g₁ g₂) = eval v₁ g₁ + eval v₂ g₂ := by
  rw [eval_splitHypersurfaceFinPoly, show (fun i ↦ Fin.append v₁ v₂ (Fin.castAdd m₂ i)) = v₁ from
    _root_.funext (Fin.append_left v₁ v₂), show (fun j ↦ Fin.append v₁ v₂ (Fin.natAdd m₁ j)) = v₂
    from _root_.funext (Fin.append_right v₁ v₂)]

/-- Homogeneity of `splitHypersurfaceFinPoly g₁ g₂`. -/
theorem isHomogeneous_splitHypersurfaceFinPoly {d : ℕ} {g₁ : MvPolynomial (Fin m₁) R}
    {g₂ : MvPolynomial (Fin m₂) R} (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d) :
    (splitHypersurfaceFinPoly g₁ g₂).IsHomogeneous d :=
  (isHomogeneous_splitHypersurfacePoly h₁ h₂).rename_isHomogeneous

/-- Partial derivative of `splitHypersurfaceFinPoly g₁ g₂` along `Fin.castAdd m₂ i`. -/
@[simp, grind =]
theorem pderiv_splitHypersurfaceFinPoly_castAdd (g₁ : MvPolynomial (Fin m₁) R)
    (g₂ : MvPolynomial (Fin m₂) R) (i : Fin m₁) :
    pderiv (Fin.castAdd m₂ i) (splitHypersurfaceFinPoly g₁ g₂) =
      rename (Fin.castAdd m₂) (pderiv i g₁) := by
  rw [splitHypersurfaceFinPoly_def, show Fin.castAdd m₂ i = finSumFinEquiv (Sum.inl i) from rfl,
    pderiv_rename finSumFinEquiv.injective, pderiv_splitHypersurfacePoly_inl, rename_rename]; rfl

/-- Partial derivative of `splitHypersurfaceFinPoly g₁ g₂` along `Fin.natAdd m₁ j`. -/
@[simp, grind =]
theorem pderiv_splitHypersurfaceFinPoly_natAdd (g₁ : MvPolynomial (Fin m₁) R)
    (g₂ : MvPolynomial (Fin m₂) R) (j : Fin m₂) :
    pderiv (Fin.natAdd m₁ j) (splitHypersurfaceFinPoly g₁ g₂) =
      rename (Fin.natAdd m₁) (pderiv j g₂) := by
  rw [splitHypersurfaceFinPoly_def, show Fin.natAdd m₁ j = finSumFinEquiv (Sum.inr j) from rfl,
    pderiv_rename finSumFinEquiv.injective, pderiv_splitHypersurfacePoly_inr, rename_rename]; rfl
end FinSemiring

section FinRingAndField
/-- Automatic homogeneity of the right summand in `splitHypersurfaceFinPoly`. -/
theorem isHomogeneous_right_of_splitHypersurfaceFinPoly {R : Type*} [CommRing R] {d m₁ m₂ : ℕ}
    {g₁ : MvPolynomial (Fin m₁) R} {g₂ : MvPolynomial (Fin m₂) R} (h₁ : g₁.IsHomogeneous d)
    (hsplit : (splitHypersurfaceFinPoly g₁ g₂).IsHomogeneous d) : g₂.IsHomogeneous d :=
  isHomogeneous_right_of_splitHypersurfacePoly h₁ <|
    (IsHomogeneous.rename_isHomogeneous_iff finSumFinEquiv.injective).mp hsplit

/-- Automatic homogeneity of the left summand in `splitHypersurfaceFinPoly`. -/
theorem isHomogeneous_left_of_splitHypersurfaceFinPoly {R : Type*} [CommRing R] {d m₁ m₂ : ℕ}
    {g₁ : MvPolynomial (Fin m₁) R} {g₂ : MvPolynomial (Fin m₂) R} (h₂ : g₂.IsHomogeneous d)
    (hsplit : (splitHypersurfaceFinPoly g₁ g₂).IsHomogeneous d) : g₁.IsHomogeneous d :=
  isHomogeneous_left_of_splitHypersurfacePoly h₂ <|
    (IsHomogeneous.rename_isHomogeneous_iff finSumFinEquiv.injective).mp hsplit

variable {K : Type*} [Field K] {d m m₁ m₂ : ℕ} {g : MvPolynomial (Fin m) K}
  {g₁ : MvPolynomial (Fin m₁) K} {g₂ : MvPolynomial (Fin m₂) K}

/-- Smoothness transfer to `fermatConeFinPoly d g` when `(d : K) ≠ 0`. -/
theorem isSmoothHypersurfaceForm_fermatConeFinPoly (hd : (d : K) ≠ 0)
    (hg : IsSmoothHypersurfaceForm d g) : IsSmoothHypersurfaceForm d (fermatConeFinPoly d g) := by
  rw [← rename_optionFinEquiv_fermatConePoly, IsSmoothHypersurfaceForm.rename_iff]
  exact isSmoothHypersurfaceForm_fermatConePoly hd hg

/-- For `2 ≤ d` with `(d : K) ≠ 0`, `fermatConeFinPoly d g` is smooth iff `g` is smooth. -/
theorem isSmoothHypersurfaceForm_fermatConeFinPoly_iff (hd2 : 2 ≤ d) (hd : (d : K) ≠ 0) :
    IsSmoothHypersurfaceForm d (fermatConeFinPoly d g) ↔ IsSmoothHypersurfaceForm d g := by
  rw [← rename_optionFinEquiv_fermatConePoly, IsSmoothHypersurfaceForm.rename_iff]
  exact isSmoothHypersurfaceForm_fermatConePoly_iff hd2 hd

/-- Sharp left-summand smoothness for `splitHypersurfaceFinPoly` at `1 ≤ d` if `g₁ ≠ 0`. -/
theorem isSmoothHypersurfaceForm_left_of_splitHypersurfaceFinPoly_of_ne_zero (hd : 1 ≤ d)
    (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d)
    (hsplit : IsSmoothHypersurfaceForm d (splitHypersurfaceFinPoly g₁ g₂)) (hg₁ : g₁ ≠ 0) :
    IsSmoothHypersurfaceForm d g₁ :=
  isSmoothHypersurfaceForm_left_of_splitHypersurfacePoly_of_ne_zero hd h₁ h₂
    ((IsSmoothHypersurfaceForm.rename_iff finSumFinEquiv).mp hsplit) hg₁

/-- Sharp right-summand smoothness for `splitHypersurfaceFinPoly` at `1 ≤ d` if `g₂ ≠ 0`. -/
theorem isSmoothHypersurfaceForm_right_of_splitHypersurfaceFinPoly_of_ne_zero (hd : 1 ≤ d)
    (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d)
    (hsplit : IsSmoothHypersurfaceForm d (splitHypersurfaceFinPoly g₁ g₂)) (hg₂ : g₂ ≠ 0) :
    IsSmoothHypersurfaceForm d g₂ :=
  isSmoothHypersurfaceForm_right_of_splitHypersurfacePoly_of_ne_zero hd h₁ h₂
    ((IsSmoothHypersurfaceForm.rename_iff finSumFinEquiv).mp hsplit) hg₂

/-- For `2 ≤ d` with `(d : K) ≠ 0`, `splitHypersurfaceFinPoly g₁ g₂` is smooth iff `g₁, g₂`
are smooth. -/
theorem isSmoothHypersurfaceForm_splitHypersurfaceFinPoly_iff (hd2 : 2 ≤ d) (hd : (d : K) ≠ 0)
    (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d) :
    IsSmoothHypersurfaceForm d (splitHypersurfaceFinPoly g₁ g₂) ↔
      IsSmoothHypersurfaceForm d g₁ ∧ IsSmoothHypersurfaceForm d g₂ := by
  rw [splitHypersurfaceFinPoly_def, IsSmoothHypersurfaceForm.rename_iff]
  exact isSmoothHypersurfaceForm_splitHypersurfacePoly_iff hd2 hd h₁ h₂

/-- For `2 ≤ d`, `(d : K) ≠ 0`, split smoothness implies smoothness of `fermatConeFinPoly d g₁`. -/
theorem isSmoothHypersurfaceForm_fermatConeFinPoly_left_of_split (hd2 : 2 ≤ d) (hd : (d : K) ≠ 0)
    (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d)
    (hsplit : IsSmoothHypersurfaceForm d (splitHypersurfaceFinPoly g₁ g₂)) :
    IsSmoothHypersurfaceForm d (fermatConeFinPoly d g₁) :=
  isSmoothHypersurfaceForm_fermatConeFinPoly hd
    ((isSmoothHypersurfaceForm_splitHypersurfaceFinPoly_iff hd2 hd h₁ h₂).mp hsplit).1

/-- For `2 ≤ d`, `(d : K) ≠ 0`, split smoothness implies smoothness of `fermatConeFinPoly d g₂`. -/
theorem isSmoothHypersurfaceForm_fermatConeFinPoly_right_of_split (hd2 : 2 ≤ d) (hd : (d : K) ≠ 0)
    (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d)
    (hsplit : IsSmoothHypersurfaceForm d (splitHypersurfaceFinPoly g₁ g₂)) :
    IsSmoothHypersurfaceForm d (fermatConeFinPoly d g₂) :=
  isSmoothHypersurfaceForm_fermatConeFinPoly hd
    ((isSmoothHypersurfaceForm_splitHypersurfaceFinPoly_iff hd2 hd h₁ h₂).mp hsplit).2
end FinRingAndField
end FinSpecializations
end FermatConeAndSplit

/-! ### Part 3: Katsura–Shioda rational map, open-slice dominance, and blowup resolution -/

section ShiodaResolution
private theorem finAppend_castAdd_natAdd {α : Type*} {m₁ m₂ : ℕ} (v : Fin (m₁ + m₂) → α) :
    Fin.append (fun i ↦ v (Fin.castAdd m₂ i)) (fun j ↦ v (Fin.natAdd m₁ j)) = v :=
  _root_.funext fun k ↦
    Fin.addCases (fun i ↦ by simp [Fin.append_left]) (fun j ↦ by simp [Fin.append_right]) k

variable {K : Type*} [Field K]

/-- Over an algebraically closed field `K`, `-1` admits a `d`-th root for every `1 ≤ d`. -/
theorem exists_pow_eq_neg_one [IsAlgClosed K] {d : ℕ} (hd : 1 ≤ d) : ∃ ζ : K, ζ ^ d = -1 :=
  IsAlgClosed.exists_pow_nat_eq (-1 : K) hd

private theorem ne_zero_of_pow_eq_neg_one {d : ℕ} (hd : 1 ≤ d) {ζ : K} (hζ : ζ ^ d = -1) :
    ζ ≠ 0 := by
  rintro rfl; rw [zero_pow (by omega : d ≠ 0)] at hζ
  exact one_ne_zero (neg_eq_zero.mp hζ.symm)

private theorem finSnoc_ne_zero_of_left {m : ℕ} {u : Fin m → K} (hu : u ≠ 0) (c : K) :
    (Fin.snoc u c : Fin (m + 1) → K) ≠ 0 :=
  fun h0 ↦ hu <| _root_.funext fun i ↦ by simpa using congrFun h0 i.castSucc

private theorem finSnoc_ne_zero_of_right {m : ℕ} (u : Fin m → K) {c : K} (hc : c ≠ 0) :
    (Fin.snoc u c : Fin (m + 1) → K) ≠ 0 := fun h0 ↦ hc (by simpa using congrFun h0 (Fin.last m))

private theorem finAppend_ne_zero_of_left {m₁ m₂ : ℕ} {u₁ : Fin m₁ → K} (hu₁ : u₁ ≠ 0)
    (u₂ : Fin m₂ → K) : Fin.append u₁ u₂ ≠ 0 := fun h0 ↦ hu₁ <| _root_.funext fun i ↦ by
  simpa [Fin.append_left] using congrFun h0 (Fin.castAdd m₂ i)

private theorem finAppend_ne_zero_of_right {m₁ m₂ : ℕ} (u₁ : Fin m₁ → K) {u₂ : Fin m₂ → K}
    (hu₂ : u₂ ≠ 0) : Fin.append u₁ u₂ ≠ 0 := fun h0 ↦ hu₂ <| _root_.funext fun j ↦ by
  simpa [Fin.append_right] using congrFun h0 (Fin.natAdd m₁ j)

private theorem finAppend_smul {m₁ m₂ : ℕ} (c : K) (u₁ : Fin m₁ → K) (u₂ : Fin m₂ → K) :
    c • Fin.append u₁ u₂ = Fin.append (c • u₁) (c • u₂) := _root_.funext fun k ↦
  Fin.addCases (fun i ↦ by simp [Fin.append_left]) (fun j ↦ by simp [Fin.append_right]) k

private theorem mk_eq_of_smul_rep {n : ℕ} {v : Fin n → K} (hv : v ≠ 0) {q : ℙ K (Fin n → K)}
    {c : K} (hc : c ≠ 0) (heq : v = c • q.rep) : Projectivization.mk K v hv = q := by
  conv_rhs => rw [← q.mk_rep]
  exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr ⟨Units.mk0 c hc, heq.symm⟩

private theorem rep_last_eq_zero_iff {m : ℕ} {v : Fin (m + 1) → K} (hv : v ≠ 0) :
    (Projectivization.mk K v hv).rep (Fin.last m) = 0 ↔ v (Fin.last m) = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [← ha, Units.smul_def, Pi.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right a.ne_zero]

private theorem finInit_rep_ne_zero {d m : ℕ} (hd : 1 ≤ d) {g : MvPolynomial (Fin m) K}
    (hg : g.IsHomogeneous d) {p : ℙ K (Fin (m + 1) → K)}
    (hp : p ∈ (fermatConeFinPoly d g).hypersurfaceLocus) : Fin.init p.rep ≠ 0 := by
  intro hinit
  have hvf := (mem_hypersurfaceLocus_iff_eval_rep (isHomogeneous_fermatConeFinPoly hg) p).mp hp
  rw [eval_fermatConeFinPoly, hinit, eval_zero_of_isHomogeneous hg (by omega), zero_add] at hvf
  apply p.rep_ne_zero; rw [← Fin.snoc_init_self p.rep, hinit, eq_zero_of_pow_eq_zero hvf]
  exact _root_.funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i

private theorem eval_shioda_append_eq_zero {d m₁ m₂ : ℕ} {g₁ : MvPolynomial (Fin m₁) K}
    {g₂ : MvPolynomial (Fin m₂) K} (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d)
    {ζ : K} (hζ : ζ ^ d = -1) {v₁ : Fin (m₁ + 1) → K} {v₂ : Fin (m₂ + 1) → K}
    (hv₁ : eval v₁ (fermatConeFinPoly d g₁) = 0) (hv₂ : eval v₂ (fermatConeFinPoly d g₂) = 0)
    {s t : K} (hrel : s * v₂ (Fin.last m₂) = t * v₁ (Fin.last m₁)) :
    eval (Fin.append (t • Fin.init v₁) ((ζ * s) • Fin.init v₂))
      (splitHypersurfaceFinPoly g₁ g₂) = 0 := by
  rw [eval_fermatConeFinPoly] at hv₁ hv₂
  rw [eval_append_splitHypersurfaceFinPoly, h₁.eval_smul, h₂.eval_smul,
    eq_neg_of_add_eq_zero_left hv₁, eq_neg_of_add_eq_zero_left hv₂, mul_pow, hζ]
  have hpow : (s * v₂ (Fin.last m₂)) ^ d = (t * v₁ (Fin.last m₁)) ^ d := congrArg (· ^ d) hrel
  rw [mul_pow, mul_pow] at hpow; linear_combination hpow

private theorem mk_snoc_init_eq {m : ℕ} (p : ℙ K (Fin (m + 1) → K))
    (hlast : p.rep (Fin.last m) = 0) (hinit : Fin.init p.rep ≠ 0) :
    Projectivization.mk K (Fin.snoc (Projectivization.mk K (Fin.init p.rep) hinit).rep 0)
      (finSnoc_ne_zero_of_left
        (Projectivization.mk K (Fin.init p.rep) hinit).rep_ne_zero 0) = p := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K (Fin.init p.rep) hinit
  refine mk_eq_of_smul_rep _ a.ne_zero (_root_.funext fun i ↦ Fin.lastCases (by simp [hlast])
    (fun j ↦ by simpa [Fin.init, Units.smul_def] using (congrFun ha j).symm) i)

private theorem mk_init_snoc_eq {m : ℕ} (q : ℙ K (Fin m → K))
    (hinit : Fin.init (Projectivization.mk K (Fin.snoc q.rep (0 : K) : Fin (m + 1) → K)
      (finSnoc_ne_zero_of_left q.rep_ne_zero 0)).rep ≠ 0) :
    Projectivization.mk K (Fin.init (Projectivization.mk K
      (Fin.snoc q.rep (0 : K) : Fin (m + 1) → K)
      (finSnoc_ne_zero_of_left q.rep_ne_zero 0)).rep) hinit = q := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K
    (Fin.snoc q.rep (0 : K) : Fin (m + 1) → K) (finSnoc_ne_zero_of_left q.rep_ne_zero 0)
  exact mk_eq_of_smul_rep _ a.ne_zero
    (_root_.funext fun i ↦ by rw [← ha]; simp [Fin.init, Units.smul_def])

variable {m₁ m₂ : ℕ}

/-- Indeterminacy center (codimension 2) of the Katsura–Shioda rational map inside `X₁ × X₂`. -/
noncomputable def shiodaFinCenter (d : ℕ) (g₁ : MvPolynomial (Fin m₁) K)
    (g₂ : MvPolynomial (Fin m₂) K) : Set (ℙ K (Fin (m₁ + 1) → K) × ℙ K (Fin (m₂ + 1) → K)) :=
  {p | p.1 ∈ (fermatConeFinPoly d g₁).hypersurfaceLocus ∧
       p.2 ∈ (fermatConeFinPoly d g₂).hypersurfaceLocus ∧
       p.1.rep (Fin.last m₁) = 0 ∧ p.2.rep (Fin.last m₂) = 0}

/-- Definitional unfolding of `MvPolynomial.shiodaFinCenter`. -/
theorem shiodaFinCenter_def (d : ℕ) (g₁ : MvPolynomial (Fin m₁) K)
    (g₂ : MvPolynomial (Fin m₂) K) :
    shiodaFinCenter d g₁ g₂ = {p | p.1 ∈ (fermatConeFinPoly d g₁).hypersurfaceLocus ∧
      p.2 ∈ (fermatConeFinPoly d g₂).hypersurfaceLocus ∧
      p.1.rep (Fin.last m₁) = 0 ∧ p.2.rep (Fin.last m₂) = 0} := by rfl

/-- Membership characterization of `MvPolynomial.shiodaFinCenter`. -/
@[grind =]
theorem mem_shiodaFinCenter_iff {d : ℕ} {g₁ : MvPolynomial (Fin m₁) K}
    {g₂ : MvPolynomial (Fin m₂) K} {p : ℙ K (Fin (m₁ + 1) → K) × ℙ K (Fin (m₂ + 1) → K)} :
    p ∈ shiodaFinCenter d g₁ g₂ ↔ p.1 ∈ (fermatConeFinPoly d g₁).hypersurfaceLocus ∧
      p.2 ∈ (fermatConeFinPoly d g₂).hypersurfaceLocus ∧
      p.1.rep (Fin.last m₁) = 0 ∧ p.2.rep (Fin.last m₂) = 0 := by rfl

section FixedForms
variable {d : ℕ} {g₁ : MvPolynomial (Fin m₁) K} {g₂ : MvPolynomial (Fin m₂) K} {ζ : K}

/-- Homogeneous-coordinate characterization of `MvPolynomial.shiodaFinCenter`. -/
theorem mk_mem_shiodaFinCenter_iff (hd : 1 ≤ d) (h₁ : g₁.IsHomogeneous d)
    (h₂ : g₂.IsHomogeneous d) {v₁ : Fin (m₁ + 1) → K} (hv₁ : v₁ ≠ 0)
    {v₂ : Fin (m₂ + 1) → K} (hv₂ : v₂ ≠ 0) :
    (Projectivization.mk K v₁ hv₁, Projectivization.mk K v₂ hv₂) ∈ shiodaFinCenter d g₁ g₂ ↔
      eval (Fin.init v₁) g₁ = 0 ∧ eval (Fin.init v₂) g₂ = 0 ∧
      v₁ (Fin.last m₁) = 0 ∧ v₂ (Fin.last m₂) = 0 := by
  rw [mem_shiodaFinCenter_iff, mk_mem_hypersurfaceLocus_iff (isHomogeneous_fermatConeFinPoly h₁),
    mk_mem_hypersurfaceLocus_iff (isHomogeneous_fermatConeFinPoly h₂), eval_fermatConeFinPoly,
    eval_fermatConeFinPoly, rep_last_eq_zero_iff, rep_last_eq_zero_iff]
  exact ⟨fun ⟨e₁, e₂, l₁, l₂⟩ ↦
      ⟨by rwa [l₁, zero_pow (by omega), add_zero] at e₁,
       by rwa [l₂, zero_pow (by omega), add_zero] at e₂, l₁, l₂⟩,
    fun ⟨e₁, e₂, l₁, l₂⟩ ↦
      ⟨by rw [e₁, l₁, zero_pow (by omega), add_zero],
       by rw [e₂, l₂, zero_pow (by omega), add_zero], l₁, l₂⟩⟩

private theorem mk_init_mem_of_cone {m : ℕ} (hd : 1 ≤ d) {g : MvPolynomial (Fin m) K}
    (hg : g.IsHomogeneous d) {p : ℙ K (Fin (m + 1) → K)}
    (hp : p ∈ (fermatConeFinPoly d g).hypersurfaceLocus) (hl : p.rep (Fin.last m) = 0) :
    Projectivization.mk K (Fin.init p.rep) (finInit_rep_ne_zero hd hg hp) ∈ g.hypersurfaceLocus :=
  (mk_mem_hypersurfaceLocus_iff hg _ _).mpr <| by
    have h := (mem_hypersurfaceLocus_iff_eval_rep (isHomogeneous_fermatConeFinPoly hg) p).mp hp
    rwa [eval_fermatConeFinPoly, hl, zero_pow (by omega), add_zero] at h

/-- Explicit equivalence identifying `shiodaFinCenter d g₁ g₂` with `V_+(g₁) × V_+(g₂)`. -/
noncomputable def shiodaFinCenterEquiv (hd : 1 ≤ d) (h₁ : g₁.IsHomogeneous d)
    (h₂ : g₂.IsHomogeneous d) :
    ↥(shiodaFinCenter d g₁ g₂) ≃ ↥g₁.hypersurfaceLocus × ↥g₂.hypersurfaceLocus where
  toFun c :=
    (⟨_, mk_init_mem_of_cone hd h₁ c.property.1 c.property.2.2.1⟩,
     ⟨_, mk_init_mem_of_cone hd h₂ c.property.2.1 c.property.2.2.2⟩)
  invFun q :=
    ⟨(Projectivization.mk K (Fin.snoc q.1.val.rep 0)
      (finSnoc_ne_zero_of_left q.1.val.rep_ne_zero 0),
      Projectivization.mk K (Fin.snoc q.2.val.rep 0)
        (finSnoc_ne_zero_of_left q.2.val.rep_ne_zero 0)),
      (mk_mem_shiodaFinCenter_iff hd h₁ h₂ _ _).mpr
        ⟨by simpa using (mem_hypersurfaceLocus_iff_eval_rep h₁ q.1.val).mp q.1.property,
         by simpa using (mem_hypersurfaceLocus_iff_eval_rep h₂ q.2.val).mp q.2.property,
         by simp, by simp⟩⟩
  left_inv c := Subtype.ext <| Prod.ext
    (mk_snoc_init_eq c.val.1 c.property.2.2.1 _) (mk_snoc_init_eq c.val.2 c.property.2.2.2 _)
  right_inv q := Prod.ext
    (Subtype.ext (mk_init_snoc_eq q.1.val _)) (Subtype.ext (mk_init_snoc_eq q.2.val _))

/-- The regular domain `(X₁ × X₂) \ shiodaFinCenter` of the Katsura–Shioda rational map. -/
noncomputable def shiodaFinDomain (d : ℕ) (g₁ : MvPolynomial (Fin m₁) K)
    (g₂ : MvPolynomial (Fin m₂) K) : Set (ℙ K (Fin (m₁ + 1) → K) × ℙ K (Fin (m₂ + 1) → K)) :=
  ((fermatConeFinPoly d g₁).hypersurfaceLocus ×ˢ
    (fermatConeFinPoly d g₂).hypersurfaceLocus) \ shiodaFinCenter d g₁ g₂

/-- Definitional unfolding of `MvPolynomial.shiodaFinDomain`. -/
theorem shiodaFinDomain_def (d : ℕ) (g₁ : MvPolynomial (Fin m₁) K)
    (g₂ : MvPolynomial (Fin m₂) K) : shiodaFinDomain d g₁ g₂ =
      ((fermatConeFinPoly d g₁).hypersurfaceLocus ×ˢ
        (fermatConeFinPoly d g₂).hypersurfaceLocus) \ shiodaFinCenter d g₁ g₂ := by rfl

/-- Membership characterization for `MvPolynomial.shiodaFinDomain`. -/
theorem mem_shiodaFinDomain_iff {p : ℙ K (Fin (m₁ + 1) → K) × ℙ K (Fin (m₂ + 1) → K)} :
    p ∈ shiodaFinDomain d g₁ g₂ ↔ p.1 ∈ (fermatConeFinPoly d g₁).hypersurfaceLocus ∧
      p.2 ∈ (fermatConeFinPoly d g₂).hypersurfaceLocus ∧
      (p.1.rep (Fin.last m₁) ≠ 0 ∨ p.2.rep (Fin.last m₂) ≠ 0) := by
  simp only [shiodaFinDomain_def, Set.mem_sdiff, Set.mem_prod, mem_shiodaFinCenter_iff, not_and]
  tauto

private theorem shiodaFinRationalVec_ne_zero (hd : 1 ≤ d) (h₁ : g₁.IsHomogeneous d)
    (h₂ : g₂.IsHomogeneous d) (hζ : ζ ^ d = -1)
    {p : ℙ K (Fin (m₁ + 1) → K) × ℙ K (Fin (m₂ + 1) → K)} (hp : p ∈ shiodaFinDomain d g₁ g₂) :
    Fin.append (p.2.rep (Fin.last m₂) • Fin.init p.1.rep)
      ((ζ * p.1.rep (Fin.last m₁)) • Fin.init p.2.rep) ≠ 0 := by
  obtain ⟨hp₁, hp₂, hne⟩ := mem_shiodaFinDomain_iff.mp hp
  rcases hne with hy | hz
  · exact finAppend_ne_zero_of_right _ <|
      smul_ne_zero (mul_ne_zero (ne_zero_of_pow_eq_neg_one hd hζ) hy)
        (finInit_rep_ne_zero hd h₂ hp₂)
  · exact finAppend_ne_zero_of_left (smul_ne_zero hz (finInit_rep_ne_zero hd h₁ hp₁)) _

/-- The Katsura–Shioda rational map `(X₁ × X₂) \ center → Z` sending
`([x₁ : y], [x₂ : z]) ↦ [z • x₁ : (ζ * y) • x₂]` for `ζ ^ d = -1`. -/
noncomputable def shiodaFinRationalMap (hd : 1 ≤ d) (h₁ : g₁.IsHomogeneous d)
    (h₂ : g₂.IsHomogeneous d) (hζ : ζ ^ d = -1) (p : ↥(shiodaFinDomain d g₁ g₂)) :
    ↥(splitHypersurfaceFinPoly g₁ g₂).hypersurfaceLocus :=
  ⟨Projectivization.mk K (Fin.append (p.val.2.rep (Fin.last m₂) • Fin.init p.val.1.rep)
      ((ζ * p.val.1.rep (Fin.last m₁)) • Fin.init p.val.2.rep))
    (shiodaFinRationalVec_ne_zero hd h₁ h₂ hζ p.property),
   (mk_mem_hypersurfaceLocus_iff (isHomogeneous_splitHypersurfaceFinPoly h₁ h₂) _ _).mpr <|
     eval_shioda_append_eq_zero h₁ h₂ hζ
       ((mem_hypersurfaceLocus_iff_eval_rep (isHomogeneous_fermatConeFinPoly h₁) p.val.1).mp
         (mem_shiodaFinDomain_iff.mp p.property).1)
       ((mem_hypersurfaceLocus_iff_eval_rep (isHomogeneous_fermatConeFinPoly h₂) p.val.2).mp
         (mem_shiodaFinDomain_iff.mp p.property).2.1) (mul_comm _ _)⟩

/-- Homogeneous-coordinate formula for `MvPolynomial.shiodaFinRationalMap`. -/
theorem shiodaFinRationalMap_mk (hd : 1 ≤ d) (h₁ : g₁.IsHomogeneous d)
    (h₂ : g₂.IsHomogeneous d) (hζ : ζ ^ d = -1) {v₁ : Fin (m₁ + 1) → K} (hv₁ : v₁ ≠ 0)
    {v₂ : Fin (m₂ + 1) → K} (hv₂ : v₂ ≠ 0)
    (hp : (Projectivization.mk K v₁ hv₁, Projectivization.mk K v₂ hv₂) ∈ shiodaFinDomain d g₁ g₂)
    (hvec : Fin.append (v₂ (Fin.last m₂) • Fin.init v₁)
      ((ζ * v₁ (Fin.last m₁)) • Fin.init v₂) ≠ 0) :
    (shiodaFinRationalMap hd h₁ h₂ hζ ⟨_, hp⟩).val = Projectivization.mk K (Fin.append
      (v₂ (Fin.last m₂) • Fin.init v₁) ((ζ * v₁ (Fin.last m₁)) • Fin.init v₂)) hvec := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v₁ hv₁
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep K v₂ hv₂
  rw [shiodaFinRationalMap, Projectivization.mk_eq_mk_iff]; refine ⟨a * b, ?_⟩
  rw [← ha, ← hb, Units.smul_def, Units.smul_def, Units.smul_def, Units.val_mul, finAppend_smul]
  congr 1 <;> funext i <;> simp only [Fin.init, Pi.smul_apply, smul_eq_mul] <;> ring

/-- The open slice `{[u₁ : u₂] ∈ Z | g₁(u₁) ≠ 0}` of the split hypersurface `Z`. -/
noncomputable def shiodaFinOpenSlice (g₁ : MvPolynomial (Fin m₁) K)
    (g₂ : MvPolynomial (Fin m₂) K) : Set ↥(splitHypersurfaceFinPoly g₁ g₂).hypersurfaceLocus :=
  {q | eval (fun i ↦ q.val.rep (Fin.castAdd m₂ i)) g₁ ≠ 0}

/-- Definitional unfolding of `MvPolynomial.shiodaFinOpenSlice`. -/
theorem shiodaFinOpenSlice_def (g₁ : MvPolynomial (Fin m₁) K) (g₂ : MvPolynomial (Fin m₂) K) :
    shiodaFinOpenSlice g₁ g₂ = {q | eval (fun i ↦ q.val.rep (Fin.castAdd m₂ i)) g₁ ≠ 0} := by rfl

/-- Membership characterization of `MvPolynomial.shiodaFinOpenSlice`. -/
@[simp, grind =]
theorem mem_shiodaFinOpenSlice_iff {q : ↥(splitHypersurfaceFinPoly g₁ g₂).hypersurfaceLocus} :
    q ∈ shiodaFinOpenSlice g₁ g₂ ↔ eval (fun i ↦ q.val.rep (Fin.castAdd m₂ i)) g₁ ≠ 0 := by rfl

private theorem exists_shioda_yz [IsAlgClosed K] (hd : 1 ≤ d) (h₁ : g₁.IsHomogeneous d)
    (h₂ : g₂.IsHomogeneous d) (hζ : ζ ^ d = -1)
    (q : ↥(splitHypersurfaceFinPoly g₁ g₂).hypersurfaceLocus) :
    ∃ y : K, y ^ d = -eval (fun i ↦ q.val.rep (Fin.castAdd m₂ i)) g₁ ∧
      (ζ * y) ^ d = -eval (fun j ↦ q.val.rep (Fin.natAdd m₁ j)) g₂ := by
  have hsum := (mem_hypersurfaceLocus_iff_eval_rep
    (isHomogeneous_splitHypersurfaceFinPoly h₁ h₂) q.val).mp q.property
  rw [eval_splitHypersurfaceFinPoly] at hsum
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq
    (-eval (fun i ↦ q.val.rep (Fin.castAdd m₂ i)) g₁) hd
  exact ⟨y, hy, by rw [mul_pow, hζ, hy]; linear_combination hsum⟩

/-- Open-slice dominance of `shiodaFinRationalMap` over an algebraically closed field `K`. -/
theorem shiodaFinOpenSlice_subset_range [IsAlgClosed K] (hd : 1 ≤ d) (h₁ : g₁.IsHomogeneous d)
    (h₂ : g₂.IsHomogeneous d) (hζ : ζ ^ d = -1) :
    shiodaFinOpenSlice g₁ g₂ ⊆ Set.range (shiodaFinRationalMap hd h₁ h₂ hζ) := by
  intro q hq
  obtain ⟨y, hy, hz⟩ := exists_shioda_yz hd h₁ h₂ hζ q
  have hy_ne : y ≠ 0 := fun h0 ↦ hq <| by
    rw [h0, zero_pow (by omega)] at hy; exact neg_eq_zero.mp hy.symm
  have hz_ne : ζ * y ≠ 0 := mul_ne_zero (ne_zero_of_pow_eq_neg_one hd hζ) hy_ne
  let u₁ : Fin m₁ → K := fun i ↦ q.val.rep (Fin.castAdd m₂ i)
  let u₂ : Fin m₂ → K := fun j ↦ q.val.rep (Fin.natAdd m₁ j)
  let v₁ : Fin (m₁ + 1) → K := Fin.snoc u₁ y; let v₂ : Fin (m₂ + 1) → K := Fin.snoc u₂ (ζ * y)
  have hv₁ := finSnoc_ne_zero_of_right u₁ hy_ne; have hv₂ := finSnoc_ne_zero_of_right u₂ hz_ne
  have hp : (Projectivization.mk K v₁ hv₁, Projectivization.mk K v₂ hv₂) ∈
      shiodaFinDomain d g₁ g₂ := by
    rw [mem_shiodaFinDomain_iff, mk_mem_hypersurfaceLocus_iff (isHomogeneous_fermatConeFinPoly h₁),
      mk_mem_hypersurfaceLocus_iff (isHomogeneous_fermatConeFinPoly h₂), eval_fermatConeFinPoly,
      eval_fermatConeFinPoly]
    refine ⟨by simp [v₁, u₁, hy], by simp [v₂, u₂, hz], Or.inl ?_⟩
    rw [ne_eq, rep_last_eq_zero_iff]; simpa [v₁] using hy_ne
  have hvec : Fin.append (v₂ (Fin.last m₂) • Fin.init v₁)
      ((ζ * v₁ (Fin.last m₁)) • Fin.init v₂) = (ζ * y) • q.val.rep := by
    rw [← finAppend_castAdd_natAdd q.val.rep, finAppend_smul]; simp [v₁, v₂, u₁, u₂]
  refine ⟨⟨_, hp⟩, Subtype.ext ?_⟩
  rw [shiodaFinRationalMap_mk hd h₁ h₂ hζ hv₁ hv₂ hp (hvec ▸ smul_ne_zero hz_ne q.val.rep_ne_zero)]
  exact mk_eq_of_smul_rep _ hz_ne hvec

private theorem exists_eval_ne_zero_of_ne_zero [Infinite K] {σ : Type*} {g : MvPolynomial σ K}
    (hg : g ≠ 0) : ∃ v : σ → K, eval v g ≠ 0 := by
  by_contra h; push Not at h; exact hg (MvPolynomial.funext_iff.mpr fun v ↦ by simp [h v])

/-- Over an algebraically closed field `K`, `shiodaFinOpenSlice g₁ g₂` is nonempty whenever
`1 ≤ d` and `g₁, g₂` are nonzero homogeneous forms of degree `d`. -/
theorem shiodaFinOpenSlice_nonempty [IsAlgClosed K] (hd : 1 ≤ d) (h₁ : g₁.IsHomogeneous d)
    (h₂ : g₂.IsHomogeneous d) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) :
    (shiodaFinOpenSlice g₁ g₂).Nonempty := by
  obtain ⟨u₁, hu₁⟩ := exists_eval_ne_zero_of_ne_zero hg₁
  obtain ⟨u₂, hu₂⟩ := exists_eval_ne_zero_of_ne_zero hg₂
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-eval u₁ g₁ / eval u₂ g₂) hd
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hu₁ (h0 ▸ eval_zero_of_isHomogeneous h₁ (by omega))
  let w : Fin (m₁ + m₂) → K := Fin.append u₁ (c • u₂)
  have hw := finAppend_ne_zero_of_left hu₁_ne (c • u₂)
  have hmem : Projectivization.mk K w hw ∈ (splitHypersurfaceFinPoly g₁ g₂).hypersurfaceLocus := by
    rw [mk_mem_hypersurfaceLocus_iff (isHomogeneous_splitHypersurfaceFinPoly h₁ h₂),
      eval_append_splitHypersurfaceFinPoly, h₂.eval_smul, hc]
    field_simp [hu₂]; ring
  refine ⟨⟨Projectivization.mk K w hw, hmem⟩, ?_⟩
  rw [mem_shiodaFinOpenSlice_iff]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K w hw
  have hcomp : (fun i ↦ (Projectivization.mk K w hw).rep (Fin.castAdd m₂ i)) = (a : K) • u₁ :=
    _root_.funext fun i ↦ by
      rw [← ha, Units.smul_def, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      simp [w, Fin.append_left]
  rw [hcomp, h₁.eval_smul]
  exact mul_ne_zero (pow_ne_zero d a.ne_zero) hu₁

/-- Incidence locus cutting out the explicit blowup of `X₁ × X₂` along `shiodaFinCenter`
inside `(X₁ × X₂) × Z`. -/
@[expose] noncomputable def shiodaFinBlowupLocus (d : ℕ) (g₁ : MvPolynomial (Fin m₁) K)
    (g₂ : MvPolynomial (Fin m₂) K) (ζ : K) :
    Set ((ℙ K (Fin (m₁ + 1) → K) × ℙ K (Fin (m₂ + 1) → K)) × ℙ K (Fin (m₁ + m₂) → K)) :=
  {b | b.1.1 ∈ (fermatConeFinPoly d g₁).hypersurfaceLocus ∧
    b.1.2 ∈ (fermatConeFinPoly d g₂).hypersurfaceLocus ∧
    b.2 ∈ (splitHypersurfaceFinPoly g₁ g₂).hypersurfaceLocus ∧
    ∃ (s t : K) (hne : Fin.append (t • Fin.init b.1.1.rep) ((ζ * s) • Fin.init b.1.2.rep) ≠ 0),
      s * b.1.2.rep (Fin.last m₂) = t * b.1.1.rep (Fin.last m₁) ∧
      b.2 = Projectivization.mk K
        (Fin.append (t • Fin.init b.1.1.rep) ((ζ * s) • Fin.init b.1.2.rep)) hne}

/-- Definitional unfolding of `MvPolynomial.shiodaFinBlowupLocus`. -/
theorem shiodaFinBlowupLocus_def (d : ℕ) (g₁ : MvPolynomial (Fin m₁) K)
    (g₂ : MvPolynomial (Fin m₂) K) (ζ : K) : shiodaFinBlowupLocus d g₁ g₂ ζ =
      {b | b.1.1 ∈ (fermatConeFinPoly d g₁).hypersurfaceLocus ∧
        b.1.2 ∈ (fermatConeFinPoly d g₂).hypersurfaceLocus ∧
        b.2 ∈ (splitHypersurfaceFinPoly g₁ g₂).hypersurfaceLocus ∧
        ∃ (s t : K) (hne : Fin.append (t • Fin.init b.1.1.rep)
            ((ζ * s) • Fin.init b.1.2.rep) ≠ 0),
          s * b.1.2.rep (Fin.last m₂) = t * b.1.1.rep (Fin.last m₁) ∧
          b.2 = Projectivization.mk K
            (Fin.append (t • Fin.init b.1.1.rep) ((ζ * s) • Fin.init b.1.2.rep)) hne} := by rfl

/-- The explicit incidence blowup of `X₁ × X₂` along `shiodaFinCenter`. -/
abbrev ShiodaFinBlowup (d : ℕ) (g₁ : MvPolynomial (Fin m₁) K)
    (g₂ : MvPolynomial (Fin m₂) K) (ζ : K) := ↥(shiodaFinBlowupLocus d g₁ g₂ ζ)

/-- The blowdown projection `ShiodaFinBlowup d g₁ g₂ ζ → ℙ^{m₁} × ℙ^{m₂}`. -/
def shiodaFinBlowdown (b : ShiodaFinBlowup d g₁ g₂ ζ) :
    ℙ K (Fin (m₁ + 1) → K) × ℙ K (Fin (m₂ + 1) → K) := b.val.1

/-- Definitional unfolding of `MvPolynomial.shiodaFinBlowdown`. -/
@[simp, grind =]
theorem shiodaFinBlowdown_def (b : ShiodaFinBlowup d g₁ g₂ ζ) :
    shiodaFinBlowdown b = b.val.1 := by rfl

/-- Resolved morphism `ShiodaFinBlowup d g₁ g₂ ζ → Z` extending `shiodaFinRationalMap`. -/
def shiodaFinResolvedMap (b : ShiodaFinBlowup d g₁ g₂ ζ) :
    ↥(splitHypersurfaceFinPoly g₁ g₂).hypersurfaceLocus := ⟨b.val.2, b.property.2.2.1⟩

/-- Definitional unfolding of `MvPolynomial.shiodaFinResolvedMap`. -/
theorem shiodaFinResolvedMap_def (b : ShiodaFinBlowup d g₁ g₂ ζ) :
    shiodaFinResolvedMap b = ⟨b.val.2, b.property.2.2.1⟩ := by rfl

/-- Underlying projective point of `MvPolynomial.shiodaFinResolvedMap`. -/
@[simp, grind =]
theorem shiodaFinResolvedMap_coe (b : ShiodaFinBlowup d g₁ g₂ ζ) :
    (shiodaFinResolvedMap b).val = b.val.2 := by rfl

/-- Homogeneous-coordinate constructor for points of `MvPolynomial.shiodaFinBlowupLocus`. -/
theorem mk_mem_shiodaFinBlowupLocus (h₁ : g₁.IsHomogeneous d) (h₂ : g₂.IsHomogeneous d)
    (hζ : ζ ^ d = -1) {v₁ : Fin (m₁ + 1) → K} (hv₁ : v₁ ≠ 0)
    {v₂ : Fin (m₂ + 1) → K} (hv₂ : v₂ ≠ 0)
    (he₁ : eval v₁ (fermatConeFinPoly d g₁) = 0)
    (he₂ : eval v₂ (fermatConeFinPoly d g₂) = 0)
    {s t : K} (hrel : s * v₂ (Fin.last m₂) = t * v₁ (Fin.last m₁))
    (hvec : Fin.append (t • Fin.init v₁) ((ζ * s) • Fin.init v₂) ≠ 0) :
    ((Projectivization.mk K v₁ hv₁, Projectivization.mk K v₂ hv₂),
      Projectivization.mk K
        (Fin.append (t • Fin.init v₁) ((ζ * s) • Fin.init v₂)) hvec) ∈
      shiodaFinBlowupLocus d g₁ g₂ ζ := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v₁ hv₁
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v₂ hv₂
  have hscale : Fin.append (((c : K) * t) • Fin.init (Projectivization.mk K v₁ hv₁).rep)
      ((ζ * ((a : K) * s)) • Fin.init (Projectivization.mk K v₂ hv₂).rep) =
      ((a : K) * (c : K)) • Fin.append (t • Fin.init v₁) ((ζ * s) • Fin.init v₂) := by
    rw [← ha, ← hc, Units.smul_def, Units.smul_def, finAppend_smul]
    congr 1 <;> funext i <;> simp only [Fin.init, Pi.smul_apply, smul_eq_mul] <;> ring
  refine ⟨(mk_mem_hypersurfaceLocus_iff (isHomogeneous_fermatConeFinPoly h₁) _ hv₁).mpr he₁,
    (mk_mem_hypersurfaceLocus_iff (isHomogeneous_fermatConeFinPoly h₂) _ hv₂).mpr he₂,
    (mk_mem_hypersurfaceLocus_iff (isHomogeneous_splitHypersurfaceFinPoly h₁ h₂) _ hvec).mpr
      (eval_shioda_append_eq_zero h₁ h₂ hζ he₁ he₂ hrel),
    (a : K) * s, (c : K) * t,
    hscale ▸ smul_ne_zero (mul_ne_zero a.ne_zero c.ne_zero) hvec, ?_, ?_⟩
  · rw [← ha, ← hc, Units.smul_def, Units.smul_def, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    linear_combination (a : K) * (c : K) * hrel
  · rw [Projectivization.mk_eq_mk_iff]; refine ⟨(a * c)⁻¹, ?_⟩
    rw [hscale, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mul, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero a.ne_zero c.ne_zero), one_smul]

/-- Off `shiodaFinCenter`, `shiodaFinBlowdown` is an exact bijection onto `shiodaFinDomain`. -/
noncomputable def shiodaFinBlowdownComplEquiv (hd : 1 ≤ d) (h₁ : g₁.IsHomogeneous d)
    (h₂ : g₂.IsHomogeneous d) (hζ : ζ ^ d = -1) :
    {b : ShiodaFinBlowup d g₁ g₂ ζ // shiodaFinBlowdown b ∈ shiodaFinDomain d g₁ g₂} ≃
      ↥(shiodaFinDomain d g₁ g₂) where
  toFun b := ⟨shiodaFinBlowdown b.val, b.property⟩
  invFun p :=
    ⟨⟨(p.val, (shiodaFinRationalMap hd h₁ h₂ hζ p).val),
      ⟨(mem_shiodaFinDomain_iff.mp p.property).1, (mem_shiodaFinDomain_iff.mp p.property).2.1,
        (shiodaFinRationalMap hd h₁ h₂ hζ p).property,
        p.val.1.rep (Fin.last m₁), p.val.2.rep (Fin.last m₂),
        shiodaFinRationalVec_ne_zero hd h₁ h₂ hζ p.property, mul_comm _ _, rfl⟩⟩, p.property⟩
  left_inv b := by
    apply Subtype.ext; apply Subtype.ext; dsimp only; refine Prod.ext
      (shiodaFinBlowdown_def b.val) ?_
    obtain ⟨_, _, hne_last⟩ := mem_shiodaFinDomain_iff.mp b.property
    obtain ⟨s, t, hne, hrel, hq⟩ := b.val.property.2.2.2
    rw [hq, shiodaFinRationalMap, Projectivization.mk_eq_mk_iff]
    simp only [shiodaFinBlowdown_def] at hne_last ⊢
    set y := b.val.val.1.1.rep (Fin.last m₁); set z := b.val.val.1.2.rep (Fin.last m₂)
    obtain ⟨c, hc, hct, hcs⟩ : ∃ c : K, c ≠ 0 ∧ c * t = z ∧ c * s = y := by
      rcases hne_last with hy | hz
      · have hs : s ≠ 0 := fun hs0 ↦ hne <| by
          have ht0 : t = 0 := (mul_eq_zero.mp (by simpa [hs0] using hrel.symm)).resolve_right hy
          simp [hs0, ht0]
        exact ⟨y / s, div_ne_zero hy hs, by field_simp [hs]; linear_combination -hrel,
          div_mul_cancel₀ y hs⟩
      · have ht : t ≠ 0 := fun ht0 ↦ hne <| by
          have hs0 : s = 0 := (mul_eq_zero.mp (by simpa [ht0] using hrel)).resolve_right hz
          simp [hs0, ht0]
        exact ⟨z / t, div_ne_zero hz ht, div_mul_cancel₀ z ht,
          by field_simp [ht]; linear_combination hrel⟩
    refine ⟨Units.mk0 c hc, ?_⟩
    rw [Units.smul_def, Units.val_mk0, finAppend_smul]
    congr 1 <;> funext i <;> simp only [Pi.smul_apply, smul_eq_mul]
    · rw [← mul_assoc, hct]
    · rw [← mul_assoc, mul_left_comm c ζ s, hcs]
  right_inv _ := rfl

/-- The resolved blowup map agrees with `shiodaFinRationalMap` off the center. -/
@[simp]
theorem shiodaFinResolvedMap_blowdownComplEquiv_symm (hd : 1 ≤ d) (h₁ : g₁.IsHomogeneous d)
    (h₂ : g₂.IsHomogeneous d) (hζ : ζ ^ d = -1) (p : ↥(shiodaFinDomain d g₁ g₂)) :
    shiodaFinResolvedMap ((shiodaFinBlowdownComplEquiv hd h₁ h₂ hζ).symm p).val =
      shiodaFinRationalMap hd h₁ h₂ hζ p := by rfl

private theorem shiodaFiberVec_ne_zero (hd : 1 ≤ d) (h₁ : g₁.IsHomogeneous d)
    (h₂ : g₂.IsHomogeneous d) (hζ : ζ ^ d = -1) (c : ↥(shiodaFinCenter d g₁ g₂))
    {w : Fin 2 → K} (hw : w ≠ 0) :
    Fin.append (w 0 • Fin.init c.val.1.rep) ((ζ * w 1) • Fin.init c.val.2.rep) ≠ 0 := by
  by_cases h0 : w 0 = 0
  · have h1 : w 1 ≠ 0 := fun h1 ↦ hw <| _root_.funext fun i ↦ by fin_cases i <;> assumption
    exact finAppend_ne_zero_of_right _ <|
      smul_ne_zero (mul_ne_zero (ne_zero_of_pow_eq_neg_one hd hζ) h1)
        (finInit_rep_ne_zero hd h₂ c.property.2.1)
  · exact finAppend_ne_zero_of_left (smul_ne_zero h0 (finInit_rep_ne_zero hd h₁ c.property.1)) _

/-- Over every `c ∈ shiodaFinCenter d g₁ g₂`, the exceptional fiber of `shiodaFinBlowdown` is
canonically bijective with `ℙ¹(K)`. -/
noncomputable def shiodaFinFiberEquiv (hd : 1 ≤ d) (h₁ : g₁.IsHomogeneous d)
    (h₂ : g₂.IsHomogeneous d) (hζ : ζ ^ d = -1) (c : ↥(shiodaFinCenter d g₁ g₂)) :
    {b : ShiodaFinBlowup d g₁ g₂ ζ // shiodaFinBlowdown b = c.val} ≃ ℙ K (Fin 2 → K) :=
  (Equiv.ofBijective
    (fun (r : ℙ K (Fin 2 → K)) ↦
      (⟨⟨(c.val, Projectivization.mk K
          (Fin.append (r.rep 0 • Fin.init c.val.1.rep) ((ζ * r.rep 1) • Fin.init c.val.2.rep))
          (shiodaFiberVec_ne_zero hd h₁ h₂ hζ c r.rep_ne_zero)),
        ⟨c.property.1, c.property.2.1,
          (mk_mem_hypersurfaceLocus_iff
            (isHomogeneous_splitHypersurfaceFinPoly h₁ h₂) _ _).mpr <|
            eval_shioda_append_eq_zero h₁ h₂ hζ
              ((mem_hypersurfaceLocus_iff_eval_rep
                (isHomogeneous_fermatConeFinPoly h₁) c.val.1).mp c.property.1)
              ((mem_hypersurfaceLocus_iff_eval_rep
                (isHomogeneous_fermatConeFinPoly h₂) c.val.2).mp c.property.2.1)
              (by rw [c.property.2.2.1, c.property.2.2.2, mul_zero, mul_zero]),
          r.rep 1, r.rep 0, shiodaFiberVec_ne_zero hd h₁ h₂ hζ c r.rep_ne_zero,
          by rw [c.property.2.2.1, c.property.2.2.2, mul_zero, mul_zero], rfl⟩⟩, rfl⟩ :
        {b : ShiodaFinBlowup d g₁ g₂ ζ // shiodaFinBlowdown b = c.val}))
    ⟨by
      intro r₁ r₂ heq
      have hq := congrArg
        (fun x : {b : ShiodaFinBlowup d g₁ g₂ ζ // shiodaFinBlowdown b = c.val} ↦ x.val.val.2) heq
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp hq
      obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp (finInit_rep_ne_zero hd h₁ c.property.1)
      obtain ⟨i₂, hi₂⟩ := Function.ne_iff.mp (finInit_rep_ne_zero hd h₂ c.property.2.1)
      have h0 : (a : K) * r₂.rep 0 = r₁.rep 0 := mul_right_cancel₀ hi₁ <| by
        have h := congrFun ha (Fin.castAdd m₂ i₁)
        simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Fin.append_left] at h
        linear_combination h
      have h1 : (a : K) * r₂.rep 1 = r₁.rep 1 :=
        mul_right_cancel₀ (mul_ne_zero (ne_zero_of_pow_eq_neg_one hd hζ) hi₂) <| by
          have h := congrFun ha (Fin.natAdd m₁ i₂)
          simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Fin.append_right] at h
          linear_combination h
      rw [← r₁.mk_rep, ← r₂.mk_rep, Projectivization.mk_eq_mk_iff]
      exact ⟨a, _root_.funext fun j ↦ by fin_cases j <;> simp [Units.smul_def, h0, h1]⟩,
     by
      rintro ⟨⟨⟨p, q⟩, -, -, -, s, t, hne, -, hq_eq⟩, hpc⟩
      change p = c.val at hpc; subst hpc
      have hw : (![t, s] : Fin 2 → K) ≠ 0 := fun h0 ↦ hne <| by
        have ht0 : t = 0 := by simpa using congrFun h0 (0 : Fin 2)
        have hs0 : s = 0 := by simpa using congrFun h0 (1 : Fin 2)
        simp [ht0, hs0]
      refine ⟨Projectivization.mk K ![t, s] hw, Subtype.ext <| Subtype.ext <| Prod.ext rfl ?_⟩
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K ![t, s] hw
      rw [hq_eq, Projectivization.mk_eq_mk_iff]; refine ⟨a, ?_⟩
      have h0 : (Projectivization.mk K ![t, s] hw).rep 0 = (a : K) * t := by
        simpa [Units.smul_def] using (congrFun ha (0 : Fin 2)).symm
      have h1 : (Projectivization.mk K ![t, s] hw).rep 1 = (a : K) * s := by
        simpa [Units.smul_def] using (congrFun ha (1 : Fin 2)).symm
      rw [h0, h1, Units.smul_def, finAppend_smul]
      congr 1 <;> funext i <;> simp only [Pi.smul_apply, smul_eq_mul] <;> ring⟩).symm

/-- **Global surjectivity of the Katsura–Shioda blowup resolution**: over an algebraically closed
field `K`, for `1 ≤ d`, nonzero degree-`d` homogeneous forms `g₁, g₂`, and `ζ ^ d = -1`,
`shiodaFinResolvedMap : ShiodaFinBlowup d g₁ g₂ ζ → Z` is surjective. -/
theorem shiodaFinResolvedMap_surjective [IsAlgClosed K] (hd : 1 ≤ d) (h₁ : g₁.IsHomogeneous d)
    (h₂ : g₂.IsHomogeneous d) (hζ : ζ ^ d = -1) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) :
    Function.Surjective
      (shiodaFinResolvedMap (d := d) (g₁ := g₁) (g₂ := g₂) (ζ := ζ)) := by
  have exists_cone {m : ℕ} {g : MvPolynomial (Fin m) K} (hg : g ≠ 0) :
      ∃ (v : Fin (m + 1) → K) (_ : v ≠ 0), eval v (fermatConeFinPoly d g) = 0 := by
    obtain ⟨x, hx⟩ := exists_eval_ne_zero_of_ne_zero hg
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (-eval x g) hd
    have hy_ne : y ≠ 0 := fun h0 ↦ hx <| by
      rw [h0, zero_pow (by omega)] at hy; exact neg_eq_zero.mp hy.symm
    exact ⟨Fin.snoc x y, finSnoc_ne_zero_of_right x hy_ne, by simp [hy]⟩
  intro q
  let u₁ : Fin m₁ → K := fun i ↦ q.val.rep (Fin.castAdd m₂ i)
  let u₂ : Fin m₂ → K := fun j ↦ q.val.rep (Fin.natAdd m₁ j)
  have happend : Fin.append u₁ u₂ = q.val.rep := finAppend_castAdd_natAdd q.val.rep
  have hsum : eval u₁ g₁ + eval u₂ g₂ = 0 := by
    have h := (mem_hypersurfaceLocus_iff_eval_rep
      (isHomogeneous_splitHypersurfaceFinPoly h₁ h₂) q.val).mp q.property
    rwa [eval_splitHypersurfaceFinPoly] at h
  have hζ_ne := ne_zero_of_pow_eq_neg_one hd hζ
  by_cases hu₁ : u₁ = 0
  · have hu₂ : u₂ ≠ 0 := fun h0 ↦ q.val.rep_ne_zero
      (by rw [← happend, hu₁, h0, Fin.append_zero_zero])
    have hgu₂ : eval u₂ g₂ = 0 := by
      rwa [hu₁, eval_zero_of_isHomogeneous h₁ (by omega), zero_add] at hsum
    obtain ⟨v₁, hv₁, he₁⟩ := exists_cone hg₁
    let v₂ : Fin (m₂ + 1) → K := Fin.snoc u₂ 0
    have hvec : Fin.append ((0 : K) • Fin.init v₁) ((ζ * 1) • Fin.init v₂) =
        ζ • q.val.rep := by rw [← happend, hu₁, finAppend_smul]; simp [v₂]
    exact ⟨⟨_, mk_mem_shiodaFinBlowupLocus h₁ h₂ hζ hv₁
      (finSnoc_ne_zero_of_left hu₂ 0) he₁ (by simp [hgu₂, zero_pow (by omega : d ≠ 0)])
      (by simp) (hvec ▸ smul_ne_zero hζ_ne q.val.rep_ne_zero)⟩,
      Subtype.ext (mk_eq_of_smul_rep _ hζ_ne hvec)⟩
  · by_cases hu₂ : u₂ = 0
    · have hgu₁ : eval u₁ g₁ = 0 := by
        rwa [hu₂, eval_zero_of_isHomogeneous h₂ (by omega), add_zero] at hsum
      obtain ⟨v₂, hv₂, he₂⟩ := exists_cone hg₂
      let v₁ : Fin (m₁ + 1) → K := Fin.snoc u₁ 0
      have hvec : Fin.append ((1 : K) • Fin.init v₁) ((ζ * 0) • Fin.init v₂) =
          (1 : K) • q.val.rep := by rw [← happend, hu₂]; simp [v₁]
      exact ⟨⟨_, mk_mem_shiodaFinBlowupLocus h₁ h₂ hζ
        (finSnoc_ne_zero_of_left hu₁ 0) hv₂ (by simp [hgu₁, zero_pow (by omega : d ≠ 0)])
        he₂ (by simp) (hvec ▸ smul_ne_zero one_ne_zero q.val.rep_ne_zero)⟩,
        Subtype.ext (mk_eq_of_smul_rep _ one_ne_zero hvec)⟩
    · obtain ⟨y, hy, hz⟩ := exists_shioda_yz hd h₁ h₂ hζ q
      let v₁ : Fin (m₁ + 1) → K := Fin.snoc u₁ y; let v₂ : Fin (m₂ + 1) → K := Fin.snoc u₂ (ζ * y)
      have hvec : Fin.append (ζ • Fin.init v₁) ((ζ * 1) • Fin.init v₂) = ζ • q.val.rep := by
        rw [← happend, finAppend_smul]; simp [v₁, v₂]
      exact ⟨⟨_, mk_mem_shiodaFinBlowupLocus h₁ h₂ hζ (finSnoc_ne_zero_of_left hu₁ y)
        (finSnoc_ne_zero_of_left hu₂ (ζ * y)) (by simp [u₁, hy]) (by simp [u₂, hz]) (by simp)
        (hvec ▸ smul_ne_zero hζ_ne q.val.rep_ne_zero)⟩,
        Subtype.ext (mk_eq_of_smul_rep _ hζ_ne hvec)⟩
end FixedForms
end ShiodaResolution

/-! ### Part 4: Degree-1 zero-summand counterexample, binary root count, and witnesses -/

section DegreeOneCounterexample
variable {K : Type*} [Field K]

/-- Field-generic degree-1 zero-summand counterexample: for `g₁ = X 0` on `Fin 2` and `g₂ = 0`
on `Fin 1` at `d = 1` (`ζ = -1`), `Z`, `X₁`, `X₂` are smooth of degree `1` and `Z ⊆ ℙ²(K)` is
nontrivial, yet `shiodaFinOpenSlice g₁ g₂ = ∅` and `shiodaFinRationalMap` collapses to
`[0 : 0 : 1]`, missing `[0 : 1 : 0] ∈ Z`. -/
theorem shiodaFin_degree_one_counterexample :
    let g₁ : MvPolynomial (Fin 2) K := X 0; let g₂ : MvPolynomial (Fin 1) K := 0
    have h₁ : g₁.IsHomogeneous 1 := isHomogeneous_X K 0
    have h₂ : g₂.IsHomogeneous 1 := isHomogeneous_zero (Fin 1) K 1
    IsSmoothHypersurfaceForm 1 (splitHypersurfaceFinPoly g₁ g₂) ∧
    IsSmoothHypersurfaceForm 1 (fermatConeFinPoly 1 g₁) ∧
    IsSmoothHypersurfaceForm 1 (fermatConeFinPoly 1 g₂) ∧
    Nontrivial ↥(splitHypersurfaceFinPoly g₁ g₂).hypersurfaceLocus ∧
    shiodaFinOpenSlice g₁ g₂ = ∅ ∧
    Subsingleton (Set.range (shiodaFinRationalMap (K := K) (d := 1) le_rfl h₁ h₂
      (ζ := -1) (pow_one _))) ∧
    ∃ q : ↥(splitHypersurfaceFinPoly g₁ g₂).hypersurfaceLocus,
      q ∉ Set.range (shiodaFinRationalMap (K := K) (d := 1) le_rfl h₁ h₂
        (ζ := -1) (pow_one _)) := by
  intro g₁ g₂ h₁ h₂
  have hhom := isHomogeneous_splitHypersurfaceFinPoly h₁ h₂
  have hvA : (![0, (1 : K), 0] : Fin (2 + 1) → K) ≠ 0 := fun h ↦ by simpa using congrFun h 1
  have hvB : (![0, 0, (1 : K)] : Fin (2 + 1) → K) ≠ 0 := fun h ↦ by simpa using congrFun h 2
  let qA : ↥(splitHypersurfaceFinPoly g₁ g₂).hypersurfaceLocus :=
    ⟨Projectivization.mk K _ hvA, (mk_mem_hypersurfaceLocus_iff hhom _ hvA).mpr <|
      (eval_splitHypersurfaceFinPoly g₁ g₂ _).trans (by simp [g₁, g₂])⟩
  let qB : ↥(splitHypersurfaceFinPoly g₁ g₂).hypersurfaceLocus :=
    ⟨Projectivization.mk K _ hvB, (mk_mem_hypersurfaceLocus_iff hhom _ hvB).mpr <|
      (eval_splitHypersurfaceFinPoly g₁ g₂ _).trans (by simp [g₁, g₂])⟩
  have hAB : qA ≠ qB := fun h ↦ by
    obtain ⟨_, ha⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp (congrArg Subtype.val h)
    simpa using congrFun ha 1
  have hconst (p : ↥(shiodaFinDomain 1 g₁ g₂)) :
      shiodaFinRationalMap le_rfl h₁ h₂ (ζ := -1) (pow_one _) p = qB := by
    apply Subtype.ext
    have hz : p.val.2.rep (Fin.last 1) = 0 := by
      simpa [g₂] using (mem_hypersurfaceLocus_iff_eval_rep
        (isHomogeneous_fermatConeFinPoly h₂) p.val.2).mp (mem_shiodaFinDomain_iff.mp p.property).2.1
    have hy := (mem_shiodaFinDomain_iff.mp p.property).2.2.resolve_right (not_not.mpr hz)
    have hx₂ : p.val.2.rep 0 ≠ 0 := fun h0 ↦ p.val.2.rep_ne_zero <| _root_.funext fun i ↦ by
      fin_cases i <;> assumption
    rw [shiodaFinRationalMap, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 ((-1 : K) * p.val.1.rep (Fin.last 2) * p.val.2.rep 0)
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hy) hx₂),
      _root_.funext fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k⟩
    · rw [Fin.append_left, Units.smul_def, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hz, zero_mul]; fin_cases i <;> simp
    · fin_cases j
      rw [Fin.append_right, Units.smul_def, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      simp [Fin.init]
  refine ⟨⟨hhom, fun _ _ _ ↦ ⟨Fin.castAdd 1 0, by
      rw [pderiv_splitHypersurfaceFinPoly_castAdd]; simp [g₁]⟩⟩,
    isSmoothHypersurfaceForm_fermatConeFinPoly (by simp)
      (isSmoothHypersurfaceForm_of_isHomogeneous_one h₁ (X_ne_zero 0)),
    ⟨isHomogeneous_fermatConeFinPoly h₂, fun _ _ _ ↦ ⟨Fin.last 1, by
      rw [pderiv_fermatConeFinPoly_last]; simp⟩⟩,
    ⟨⟨qA, qB, hAB⟩⟩, ?_, ⟨fun ⟨_, px, hpx⟩ ⟨_, py, hpy⟩ ↦
      Subtype.ext (hpx.symm.trans ((hconst px).trans ((hconst py).symm.trans hpy)))⟩,
    qA, fun ⟨p, hp⟩ ↦ hAB ((hconst p).symm.trans hp).symm⟩
  ext q; simp only [mem_shiodaFinOpenSlice_iff, Set.mem_empty_iff_false, iff_false, not_not]
  have h := (mem_hypersurfaceLocus_iff_eval_rep hhom q.val).mp q.property
  rw [eval_splitHypersurfaceFinPoly] at h; simpa [g₁, g₂] using h
end DegreeOneCounterexample

section BinaryRootCount
variable {K : Type*} [Field K]

private noncomputable def dehomogUni (h : MvPolynomial (Fin 2) K) : Polynomial K :=
  aeval ![Polynomial.X, (1 : Polynomial K)] h

private theorem eval_dehomogUni (h : MvPolynomial (Fin 2) K) (t : K) :
    (dehomogUni h).eval t = eval ![t, (1 : K)] h :=
  RingHom.congr_fun (MvPolynomial.ringHom_ext (fun _ ↦ by simp)
    (fun i ↦ by fin_cases i <;> simp) :
    (Polynomial.evalRingHom t).comp (aeval ![Polynomial.X, (1 : Polynomial K)]).toRingHom =
      eval ![t, (1 : K)]) h

private theorem derivative_dehomogUni (h : MvPolynomial (Fin 2) K) :
    (dehomogUni h).derivative = dehomogUni (pderiv 0 h) := by
  induction h using MvPolynomial.induction_on with
  | C _ => simp [dehomogUni]
  | add p q hp hq => simp only [dehomogUni, map_add]; exact congrArg₂ _ hp hq
  | mul_X p i hp =>
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · simp only [dehomogUni, map_mul, aeval_X, Matrix.cons_val_zero, Polynomial.derivative_mul,
        Polynomial.derivative_X, mul_one, pderiv_mul, pderiv_X_self, map_add]
      exact congrArg (· * Polynomial.X + dehomogUni p) hp
    · simpa [dehomogUni, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)] using hp

private theorem coeff_dehomogUni_eq_sum (h : MvPolynomial (Fin 2) K) (k : ℕ) :
    (dehomogUni h).coeff k = ∑ s ∈ h.support, if s 0 = k then h.coeff s else 0 := by
  classical
  change Polynomial.lcoeff K k (dehomogUni h) = _
  conv_lhs => rw [h.as_sum]
  rw [dehomogUni, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change (aeval ![Polynomial.X, (1 : Polynomial K)] (monomial s (h.coeff s))).coeff k = _
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [Polynomial.C_mul_X_pow_eq_monomial, Finsupp.single_apply, eq_comm]

private theorem sum_fin_two_of_isHomogeneous {d : ℕ} {h : MvPolynomial (Fin 2) K}
    (hh : h.IsHomogeneous d) {s : Fin 2 →₀ ℕ} (hs : s ∈ h.support) : s 0 + s 1 = d := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
    hh (mem_support_iff.mp hs)

private theorem coeff_dehomogUni_of_gt {d : ℕ} {h : MvPolynomial (Fin 2) K}
    (hh : h.IsHomogeneous d) {k : ℕ} (hk : d < k) : (dehomogUni h).coeff k = 0 := by
  rw [coeff_dehomogUni_eq_sum]
  exact Finset.sum_eq_zero fun s hs ↦ by
    have := sum_fin_two_of_isHomogeneous hh hs; split_ifs <;> [omega; rfl]

private theorem coeff_dehomogUni_top {d : ℕ} {h : MvPolynomial (Fin 2) K}
    (hh : h.IsHomogeneous d) : (dehomogUni h).coeff d = eval ![(1 : K), 0] h := by
  rw [coeff_dehomogUni_eq_sum]; conv_rhs => rw [h.as_sum]
  rw [map_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have := sum_fin_two_of_isHomogeneous hh hs
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, one_mul]
  split_ifs with h0
  · rw [show s 1 = 0 by omega, pow_zero, mul_one]
  · rw [zero_pow (by omega : s 1 ≠ 0), mul_zero]

private theorem coeff_dehomogUni_sub_one {d : ℕ} (hd : 1 ≤ d) {h : MvPolynomial (Fin 2) K}
    (hh : h.IsHomogeneous d) : (dehomogUni h).coeff (d - 1) = eval ![(1 : K), 0] (pderiv 1 h) := by
  rw [coeff_dehomogUni_eq_sum]; conv_rhs => rw [h.as_sum]
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have := sum_fin_two_of_isHomogeneous hh hs
  rw [pderiv_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_same, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_pow, one_mul]
  split_ifs with h0
  · simp [show s 1 = 1 by omega]
  · by_cases hs10 : s 1 = 0 <;> [simp [hs10]; rw [zero_pow (by omega : s 1 - 1 ≠ 0), mul_zero]]

private theorem card_toFinset_roots_dehomogUni [DecidableEq K] [IsAlgClosed K] {d : ℕ}
    {h : MvPolynomial (Fin 2) K} (hh : IsSmoothHypersurfaceForm d h) (hP : dehomogUni h ≠ 0) :
    (dehomogUni h).roots.toFinset.card = (dehomogUni h).natDegree := by
  have hnodup : (dehomogUni h).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]; intro t; by_contra hgt
    obtain ⟨Q, hQ⟩ := (pow_dvd_pow _ (show 2 ≤ (dehomogUni h).rootMultiplicity t by
      rw [← Polynomial.count_roots]; omega)).trans (Polynomial.pow_rootMultiplicity_dvd _ t)
    have ht0 : eval ![t, (1 : K)] h = 0 := by
      rw [← eval_dehomogUni]; exact (Polynomial.mem_roots hP).mp (Multiset.count_pos.mp (by omega))
    have hp0 : eval ![t, (1 : K)] (pderiv 0 h) = 0 := by
      rw [← eval_dehomogUni, ← derivative_dehomogUni, hQ, Polynomial.derivative_mul,
        Polynomial.derivative_pow]; simp
    have heul := eval_euler_identity hh.1 ![t, (1 : K)]
    rw [Fin.sum_univ_two] at heul
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hp0, mul_zero, zero_add, one_mul, ht0] at heul
    obtain ⟨i, hi⟩ := hh.exists_pderiv_ne_zero (fun h0 ↦ by
      have h1 := congrFun h0 (1 : Fin 2); simp at h1) ht0
    fin_cases i <;> [exact hi hp0; exact hi heul]
  rw [Multiset.toFinset_card_of_nodup hnodup,
    ← Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (dehomogUni h))]

private noncomputable def affineRootsEquiv [DecidableEq K] {d : ℕ} {h : MvPolynomial (Fin 2) K}
    (hh : h.IsHomogeneous d) (hP : dehomogUni h ≠ 0) :
    ↥(dehomogUni h).roots.toFinset ≃ {q : ↥h.hypersurfaceLocus // q.val.rep 1 ≠ 0} :=
  have hne_t (t : K) : (![t, (1 : K)] : Fin 2 → K) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 (1 : Fin 2); simp at h1
  Equiv.ofBijective
    (fun t ↦ ⟨⟨Projectivization.mk K ![t.val, 1] (hne_t t.val),
        (mk_mem_hypersurfaceLocus_iff hh _ _).mpr <| by
          rw [← eval_dehomogUni]
          exact (Polynomial.mem_roots hP).mp (Multiset.mem_toFinset.mp t.property)⟩,
      fun h0 ↦ by
        obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K ![t.val, 1] (hne_t t.val)
        have h1 := congrFun ha (1 : Fin 2); simp [Units.smul_def, h0] at h1⟩)
    ⟨fun _ _ heq ↦ Subtype.ext <| by
      obtain ⟨a, ha⟩ :=
        (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp (congrArg (fun x ↦ x.val.val) heq)
      have h1 : (a : K) = 1 := by simpa [Units.smul_def] using congrFun ha (1 : Fin 2)
      simpa [Units.smul_def, h1] using (congrFun ha (0 : Fin 2)).symm,
     fun ⟨q, hq1⟩ ↦ by
      have ht_eq : Projectivization.mk K ![q.val.rep 0 / q.val.rep 1, (1 : K)]
          (hne_t (q.val.rep 0 / q.val.rep 1)) = q.val := by
        conv_rhs => rw [← q.val.mk_rep]
        exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr ⟨(Units.mk0 (q.val.rep 1) hq1)⁻¹,
          _root_.funext fun j ↦ by fin_cases j <;> simp [Units.smul_def, div_eq_inv_mul, hq1]⟩
      refine ⟨⟨_, ?_⟩, Subtype.ext (Subtype.ext ht_eq)⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def,
        eval_dehomogUni, ← mk_mem_hypersurfaceLocus_iff hh _ (hne_t _), ht_eq]; exact q.property⟩

/-- For a smooth binary homogeneous form `h : MvPolynomial (Fin 2) K` of degree `d ≥ 1` over an
algebraically closed field `K`, `V_+(h) ⊆ ℙ¹(K)` is finite and has exact cardinality `d`. -/
theorem natCard_hypersurfaceLocus_of_isSmoothHypersurfaceForm_fin_two [IsAlgClosed K] {d : ℕ}
    (hd : 1 ≤ d) {h : MvPolynomial (Fin 2) K} (hh : IsSmoothHypersurfaceForm d h) :
    Finite ↥h.hypersurfaceLocus ∧ Nat.card ↥h.hypersurfaceLocus = d := by
  classical
  have hne_inf : (![(1 : K), 0] : Fin 2 → K) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 (0 : Fin 2); simp at h1
  have hpart := (Equiv.sumCompl (fun q : ↥h.hypersurfaceLocus ↦ q.val.rep 1 = 0)).symm
  have hrep_inf (q : ℙ K (Fin 2 → K)) (hq1 : q.rep 1 = 0) :
      q = Projectivization.mk K ![(1 : K), 0] hne_inf := by
    have hq0 : q.rep 0 ≠ 0 := fun h0 ↦ q.rep_ne_zero <| _root_.funext fun j ↦ by
      fin_cases j <;> assumption
    conv_lhs => rw [← q.mk_rep]
    exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr ⟨Units.mk0 (q.rep 0) hq0,
      _root_.funext fun j ↦ by fin_cases j <;> simp [Units.smul_def, hq1]⟩
  have hroots {k : ℕ} (hc : (dehomogUni h).coeff k ≠ 0)
      (hgt : ∀ m, k < m → (dehomogUni h).coeff m = 0) :
      ∃ hP : dehomogUni h ≠ 0, (dehomogUni h).roots.toFinset.card = k := by
    have hP : dehomogUni h ≠ 0 := fun h0 ↦ hc (by rw [h0, Polynomial.coeff_zero])
    exact ⟨hP, (card_toFinset_roots_dehomogUni hh hP).trans <| le_antisymm
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt) (Polynomial.le_natDegree_of_ne_zero hc)⟩
  by_cases hinf : eval ![(1 : K), 0] h = 0
  · have heul := eval_euler_identity hh.1 ![(1 : K), 0]
    rw [Fin.sum_univ_two] at heul
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul, zero_mul, add_zero, hinf, mul_zero] at heul
    obtain ⟨i, hi⟩ := hh.exists_pderiv_ne_zero hne_inf hinf
    obtain ⟨hP, hcard⟩ := hroots (k := d - 1)
      (by rw [coeff_dehomogUni_sub_one hd hh.1]; fin_cases i <;> [exact (hi heul).elim; exact hi])
      (fun k hk ↦ by
        by_cases hkd : k = d <;> [rw [hkd, coeff_dehomogUni_top hh.1, hinf];
          exact coeff_dehomogUni_of_gt hh.1 (by omega)])
    have hinf_rep : (Projectivization.mk K ![(1 : K), 0] hne_inf).rep 1 = 0 := by
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K ![(1 : K), 0] hne_inf
      simpa [Units.smul_def] using (congrFun ha (1 : Fin 2)).symm
    let e := hpart.trans (Equiv.sumCongr
      (⟨fun _ ↦ (), fun _ ↦ ⟨⟨Projectivization.mk K ![(1 : K), 0] hne_inf,
          (mk_mem_hypersurfaceLocus_iff hh.1 _ _).mpr hinf⟩, hinf_rep⟩,
        fun ⟨q, hq1⟩ ↦ Subtype.ext (Subtype.ext (hrep_inf q.val hq1).symm), fun _ ↦ rfl⟩ :
        {q : ↥h.hypersurfaceLocus // q.val.rep 1 = 0} ≃ Unit)
      (affineRootsEquiv hh.1 hP).symm)
    exact ⟨Finite.of_equiv _ e.symm, by
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit,
        Fintype.card_coe, hcard]; omega⟩
  · obtain ⟨hP, hcard⟩ := hroots (k := d) (by rwa [coeff_dehomogUni_top hh.1])
      (fun _ hk ↦ coeff_dehomogUni_of_gt hh.1 hk)
    have : IsEmpty {q : ↥h.hypersurfaceLocus // q.val.rep 1 = 0} :=
      ⟨fun ⟨q, hq1⟩ ↦ hinf ((mk_mem_hypersurfaceLocus_iff hh.1 _ hne_inf).mp
        ((hrep_inf q.val hq1) ▸ q.property))⟩
    let e := (hpart.trans (Equiv.emptySum _ _)).trans (affineRootsEquiv hh.1 hP).symm
    exact ⟨Finite.of_equiv _ e.symm, by
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hcard]⟩

/-- Finiteness projection of `natCard_hypersurfaceLocus_of_isSmoothHypersurfaceForm_fin_two`. -/
theorem finite_hypersurfaceLocus_of_isSmoothHypersurfaceForm_fin_two [IsAlgClosed K] {d : ℕ}
    (hd : 1 ≤ d) {h : MvPolynomial (Fin 2) K} (hh : IsSmoothHypersurfaceForm d h) :
    Finite ↥h.hypersurfaceLocus :=
  (natCard_hypersurfaceLocus_of_isSmoothHypersurfaceForm_fin_two hd hh).1
end BinaryRootCount

section Witnesses
/-- Concrete `[Nontrivial]` witness over `ℚ`: `fermatPoly 4 3` is a smooth projective quartic
hypersurface, whereas `(X 0) ^ 4` is homogeneous of degree `4` and not smooth. -/
theorem exists_isSmoothHypersurfaceForm_and_not_rat :
    ∃ f₁ f₂ : MvPolynomial (Fin 3) ℚ, IsSmoothHypersurfaceForm 4 f₁ ∧
      f₂.IsHomogeneous 4 ∧ ¬ IsSmoothHypersurfaceForm 4 f₂ := by
  refine ⟨fermatPoly 4 3, (X 0 : MvPolynomial (Fin 3) ℚ) ^ 4,
    isSmoothHypersurfaceForm_fermatPoly (by norm_num), isHomogeneous_X_pow 0 4, fun hsm ↦ ?_⟩
  obtain ⟨i, hi⟩ := hsm.exists_pderiv_ne_zero (fun h ↦ by
    simpa using congrFun h (1 : Fin 3) : (![0, (1 : ℚ), 0] : Fin 3 → ℚ) ≠ 0) (by simp)
  fin_cases i <;> simp [pderiv_X] at hi
end Witnesses

end MvPolynomial

module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import PaperLib.Analysis.CStarModelTheory.LpProduct

/-!
# C*-Algebra Ultraproducts, Ultrapowers, and Matrix Ultraproducts

This module constructs the C*-algebra ultraproduct $\prod_\omega A_i$ of an arbitrary indexed
family $A : I \to \mathrm{Type}^*$ of unital C*-algebras along an ultrafilter $\omega$ on $I$,
defined as the quotient of the bounded $\ell^\infty$-product `CStarAlgebra.CStarLpProduct A` by
the closed two-sided $*$-ideal of families whose coordinate norms converge to $0$ along $\omega$.
We prove that the quotient norm coincides with the ultralimit seminorm
$\lim_{i \to \omega} \|x_i\|$, equip $\prod_\omega A_i$ with its canonical unital `CStarAlgebra`
(and `CommCStarAlgebra`) structure, establish the unit-ball lifting lemma, functoriality,
principal-ultrafilter identifications, the canonical matrix-ultraproduct $*$-isomorphism
$M_k(\prod_\omega A_i) \cong \prod_\omega M_k(A_i)$, and specialize to C*-ultrapowers $A^\omega$
and matrix ultraproducts $\prod_\omega M_{n+1}(\mathbb{C})$.

## Main declarations

- `CStarAlgebra.ultralimitNorm`: the ultralimit seminorm $\lim_{i \to \omega} \|x_i\|$ on
  `CStarLpProduct A`.
- `CStarAlgebra.vanishingIdeal`: the closed two-sided $*$-ideal
  $\{ x \in \prod^{\ell^\infty} A_i \mid \lim_{i \to \omega} \|x_i\| = 0 \}$.
- `CStarAlgebra.CStarUltraproduct`: the C*-algebra ultraproduct
  $\prod_\omega A_i := (\prod^{\ell^\infty} A_i) / I_\omega$, equipped with `CStarAlgebra` and
  `CommCStarAlgebra` instances.
- `CStarAlgebra.CStarUltrapower`: the C*-algebra ultrapower $A^\omega := \prod_\omega A$.
- `CStarAlgebra.CStarUltraproduct.mk`, `CStarAlgebra.CStarUltraproduct.norm_mk`: the quotient map
  and exact quotient norm formula $\|[x]_\omega\| = \lim_{i \to \omega} \|x_i\|$.
- `CStarAlgebra.CStarUltraproduct.quotientStarAlgHom`,
  `CStarAlgebra.CStarUltraproduct.quotientStarAlgHom_surjective`: the surjective canonical quotient
  unital $*$-homomorphism $\prod^{\ell^\infty} A_i \to \prod_\omega A_i$.
- `CStarAlgebra.CStarUltraproduct.norm_inv_max_norm_one_smul_le`,
  `CStarAlgebra.CStarUltraproduct.exists_rep_norm_le_one`: unit-ball rescaling bound and exact
  unit-ball lifting lemma for representatives in $\prod^{\ell^\infty} A_i$.
- `CStarAlgebra.CStarUltraproduct.mapStarAlgHom`,
  `CStarAlgebra.CStarUltraproduct.starAlgEquivCongr`: functoriality and isomorphism invariance of
  C*-ultraproducts.
- `CStarAlgebra.CStarUltrapower.diagStarAlgHom`,
  `CStarAlgebra.CStarUltrapower.norm_diagStarAlgHom`,
  `CStarAlgebra.CStarUltrapower.isometry_diagStarAlgHom`: isometric diagonal embedding
  $A \hookrightarrow A^\omega$.
- `CStarAlgebra.CStarUltraproduct.principalEquiv`: canonical unital $*$-isomorphism
  $\prod_{\mathrm{pure}\, i_0} A_i \cong A_{i_0}$.
- `CStarAlgebra.IsNonprincipal`, `CStarAlgebra.exists_isNonprincipal_nat`: nonprincipal ultrafilters
  and existence on $\mathbb{N}$.
- `CStarAlgebra.cstarMatrixUltraproductEquiv`, `CStarAlgebra.norm_cstarMatrix_ofMatrix_mk`:
  canonical unital $*$-isomorphism $M_k(\prod_\omega A_i) \cong \prod_\omega M_k(A_i)$ and the
  resulting matrix-norm ultralimit formula.
- `CStarAlgebra.MatrixUltraproduct`, `CStarAlgebra.matrixUltraproductPureEquiv`: matrix
  ultraproduct $\prod_\omega M_{n+1}(\mathbb{C})$ and principal-ultrafilter identification.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CStarAlgebra

section UltralimitSeminorm

variable {I : Type*} (ω : Ultrafilter I) {A : I → Type*} [∀ i, CStarAlgebra (A i)]

private lemma tendsto_limUnder_of_eventually_mem_Icc {f : I → ℝ} {a b : ℝ}
    (hf : ∀ᶠ i in (ω : Filter I), f i ∈ Set.Icc a b) :
    Tendsto f ω (𝓝 (limUnder (ω : Filter I) f)) := by
  obtain ⟨y, -, hy⟩ := isCompact_Icc.ultrafilter_le_nhds' (ω.map f) hf
  exact tendsto_nhds_limUnder ⟨y, hy⟩

private lemma limUnder_mem_Icc_of_forall_mem_Icc {f : I → ℝ} {a b : ℝ}
    (hf : ∀ i, f i ∈ Set.Icc a b) :
    limUnder (ω : Filter I) f ∈ Set.Icc a b :=
  isClosed_Icc.mem_of_tendsto
    (tendsto_limUnder_of_eventually_mem_Icc ω (Eventually.of_forall hf))
    (Eventually.of_forall hf)

/-- The ultralimit seminorm $\lim_{i \to \omega} \|x_i\|$ of an element
$x \in \prod_{i \in I}^{\ell^\infty} A_i$ along an ultrafilter $\omega$ on $I$. -/
noncomputable def ultralimitNorm (x : CStarLpProduct A) : ℝ :=
  limUnder (ω : Filter I) (fun i ↦ ‖x i‖)

private lemma norm_apply_mem_Icc (x : CStarLpProduct A) (i : I) : ‖x i‖ ∈ Set.Icc 0 ‖x‖ :=
  ⟨norm_nonneg (x i), CStarLpProduct.norm_apply_le x i⟩

/-- For every $x \in \prod_{i \in I}^{\ell^\infty} A_i$, the coordinate norms $i \mapsto \|x_i\|$
converge along $\omega$ to `ultralimitNorm ω x`. -/
lemma tendsto_norm_ultralimitNorm (x : CStarLpProduct A) :
    Tendsto (fun i ↦ ‖x i‖) ω (𝓝 (ultralimitNorm ω x)) :=
  tendsto_limUnder_of_eventually_mem_Icc ω (Eventually.of_forall (norm_apply_mem_Icc x))

/-- For any $x \in \prod_{i \in I}^{\ell^\infty} A_i$ and $r \in \mathbb{R}$,
`ultralimitNorm ω x = r` if and only if $i \mapsto \|x_i\|$ converges to $r$ along $\omega$. -/
lemma ultralimitNorm_eq_iff_tendsto {x : CStarLpProduct A} {r : ℝ} :
    ultralimitNorm ω x = r ↔ Tendsto (fun i ↦ ‖x i‖) ω (𝓝 r) :=
  ⟨fun h ↦ h ▸ tendsto_norm_ultralimitNorm ω x, fun h ↦ h.limUnder_eq⟩

lemma ultralimitNorm_nonneg (x : CStarLpProduct A) : 0 ≤ ultralimitNorm ω x :=
  (limUnder_mem_Icc_of_forall_mem_Icc ω (norm_apply_mem_Icc x)).1

lemma ultralimitNorm_le_norm (x : CStarLpProduct A) : ultralimitNorm ω x ≤ ‖x‖ :=
  (limUnder_mem_Icc_of_forall_mem_Icc ω (norm_apply_mem_Icc x)).2

@[simp] lemma ultralimitNorm_zero : ultralimitNorm ω (0 : CStarLpProduct A) = 0 := by
  rw [ultralimitNorm_eq_iff_tendsto]; simp

@[simp] lemma ultralimitNorm_neg (x : CStarLpProduct A) :
    ultralimitNorm ω (-x) = ultralimitNorm ω x := by
  simp only [ultralimitNorm, CStarLpProduct.neg_apply, norm_neg]

lemma ultralimitNorm_add_le (x y : CStarLpProduct A) :
    ultralimitNorm ω (x + y) ≤ ultralimitNorm ω x + ultralimitNorm ω y :=
  le_of_tendsto_of_tendsto (tendsto_norm_ultralimitNorm ω (x + y))
    ((tendsto_norm_ultralimitNorm ω x).add (tendsto_norm_ultralimitNorm ω y))
    (Eventually.of_forall fun i ↦ norm_add_le (x i) (y i))

lemma abs_ultralimitNorm_sub_ultralimitNorm_le (x y : CStarLpProduct A) :
    |ultralimitNorm ω x - ultralimitNorm ω y| ≤ ultralimitNorm ω (x - y) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := ultralimitNorm_add_le ω (x - y) y; rw [sub_add_cancel] at h; linarith
  · have h := ultralimitNorm_add_le ω (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, ultralimitNorm_neg] at h; linarith

lemma lipschitzWith_ultralimitNorm : LipschitzWith 1 (ultralimitNorm (A := A) ω) :=
  LipschitzWith.mk_one fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact (abs_ultralimitNorm_sub_ultralimitNorm_le ω x y).trans (ultralimitNorm_le_norm ω (x - y))

@[fun_prop] lemma continuous_ultralimitNorm : Continuous (ultralimitNorm (A := A) ω) :=
  (lipschitzWith_ultralimitNorm ω).continuous

@[simp] lemma ultralimitNorm_smul (c : ℂ) (x : CStarLpProduct A) :
    ultralimitNorm ω (c • x) = ‖c‖ * ultralimitNorm ω x := by
  rw [ultralimitNorm_eq_iff_tendsto]
  have h : (fun i ↦ ‖(c • x) i‖) = fun i ↦ ‖c‖ * ‖x i‖ := by ext i; exact norm_smul c (x i)
  rw [h]; exact (tendsto_norm_ultralimitNorm ω x).const_mul ‖c‖

lemma ultralimitNorm_mul_le (x y : CStarLpProduct A) :
    ultralimitNorm ω (x * y) ≤ ultralimitNorm ω x * ultralimitNorm ω y :=
  le_of_tendsto_of_tendsto (tendsto_norm_ultralimitNorm ω (x * y))
    ((tendsto_norm_ultralimitNorm ω x).mul (tendsto_norm_ultralimitNorm ω y))
    (Eventually.of_forall fun i ↦ norm_mul_le (x i) (y i))

@[simp] lemma ultralimitNorm_star (x : CStarLpProduct A) :
    ultralimitNorm ω (star x) = ultralimitNorm ω x := by
  simp only [ultralimitNorm, CStarLpProduct.star_apply, norm_star]

@[simp] lemma ultralimitNorm_star_mul_self (x : CStarLpProduct A) :
    ultralimitNorm ω (star x * x) = ultralimitNorm ω x ^ 2 := by
  rw [ultralimitNorm_eq_iff_tendsto]
  have h : (fun i ↦ ‖(star x * x) i‖) = fun i ↦ ‖x i‖ ^ 2 := by
    ext i
    rw [CStarLpProduct.mul_apply, CStarLpProduct.star_apply, CStarRing.norm_star_mul_self, sq]
  rw [h]; exact (tendsto_norm_ultralimitNorm ω x).pow 2

@[simp] lemma ultralimitNorm_pure (i₀ : I) (x : CStarLpProduct A) :
    ultralimitNorm (pure i₀) x = ‖x i₀‖ := by
  rw [ultralimitNorm_eq_iff_tendsto, Ultrafilter.coe_pure]
  exact tendsto_pure_nhds (fun i ↦ ‖x i‖) i₀

variable (A) in
/-- The ideal of `CStarLpProduct A` consisting of families whose coordinate norms converge to $0$
along the ultrafilter $\omega$. -/
noncomputable def vanishingIdeal : Ideal (CStarLpProduct A) where
  carrier := { x : CStarLpProduct A | ultralimitNorm ω x = 0 }
  zero_mem' := ultralimitNorm_zero ω
  add_mem' {x y} hx hy := le_antisymm
    ((ultralimitNorm_add_le ω x y).trans (by rw [hx, hy, add_zero]))
    (ultralimitNorm_nonneg ω (x + y))
  smul_mem' x {y} hy := le_antisymm
    ((ultralimitNorm_mul_le ω x y).trans (by rw [hy, mul_zero]))
    (ultralimitNorm_nonneg ω (x * y))

@[simp] lemma mem_vanishingIdeal_iff {x : CStarLpProduct A} :
    x ∈ vanishingIdeal ω A ↔ ultralimitNorm ω x = 0 := Iff.rfl

/-- The vanishing ideal `vanishingIdeal ω A` is a two-sided ideal of `CStarLpProduct A`. -/
instance isTwoSided_vanishingIdeal : (vanishingIdeal ω A).IsTwoSided where
  mul_mem_of_left {x} y hx := by
    rw [mem_vanishingIdeal_iff] at hx ⊢
    exact le_antisymm ((ultralimitNorm_mul_le ω x y).trans (by rw [hx, zero_mul]))
      (ultralimitNorm_nonneg ω (x * y))

/-- The vanishing ideal `vanishingIdeal ω A` is closed in `CStarLpProduct A`. -/
instance isClosed_vanishingIdeal : IsClosed (vanishingIdeal ω A : Set (CStarLpProduct A)) :=
  isClosed_singleton.preimage (continuous_ultralimitNorm ω)

lemma star_mem_vanishingIdeal {x : CStarLpProduct A} (hx : x ∈ vanishingIdeal ω A) :
    star x ∈ vanishingIdeal ω A := by
  rw [mem_vanishingIdeal_iff] at hx ⊢; rw [ultralimitNorm_star, hx]

lemma ultralimitNorm_add_eq_of_mem_vanishingIdeal (x : CStarLpProduct A) {z : CStarLpProduct A}
    (hz : z ∈ vanishingIdeal ω A) :
    ultralimitNorm ω (x + z) = ultralimitNorm ω x := by
  have h := abs_ultralimitNorm_sub_ultralimitNorm_le ω (x + z) x
  rw [add_sub_cancel_left, (mem_vanishingIdeal_iff ω).mp hz, abs_nonpos_iff, sub_eq_zero] at h
  exact h

end UltralimitSeminorm

section CStarUltraproductAlgebra

variable {I : Type*} (ω : Ultrafilter I) (A : I → Type*) [∀ i, CStarAlgebra (A i)]

/-- The C*-algebra ultraproduct $\prod_\omega A_i$ of a family $A : I \to \mathrm{Type}^*$ of unital
C*-algebras with respect to an ultrafilter $\omega$ on $I$, defined as the quotient of
`CStarLpProduct A` by the closed two-sided $*$-ideal `vanishingIdeal ω A`. -/
abbrev CStarUltraproduct : Type _ :=
  (CStarLpProduct A) ⧸ vanishingIdeal ω A

/-- The C*-algebra ultrapower $B^\omega$ of a unital C*-algebra $B$ with respect to an ultrafilter
$\omega$ on $I$. -/
abbrev CStarUltrapower (B : Type*) [CStarAlgebra B] : Type _ :=
  CStarUltraproduct ω (fun _ : I ↦ B)

namespace CStarUltraproduct

variable {ω A}

/-- The canonical quotient map `CStarLpProduct A → CStarUltraproduct ω A` sending a bounded family
$x$ to its equivalence class $[x]_\omega$. -/
noncomputable def mk (ω : Ultrafilter I) (x : CStarLpProduct A) : CStarUltraproduct ω A :=
  Ideal.Quotient.mk (vanishingIdeal ω A) x

/-- Involution `star` on the C*-ultraproduct $\prod_\omega A_i$, descended from
`CStarLpProduct A`. -/
noncomputable instance instStar : Star (CStarUltraproduct ω A) where
  star := Quotient.map' star fun _ _ hxy ↦ by
    rw [Submodule.quotientRel_def] at hxy ⊢
    rw [← star_sub]
    exact star_mem_vanishingIdeal ω hxy

lemma mk_surjective (ω : Ultrafilter I) : Function.Surjective (mk (A := A) ω) :=
  Ideal.Quotient.mk_surjective

@[simp] lemma mk_zero (ω : Ultrafilter I) : mk ω (0 : CStarLpProduct A) = 0 :=
  map_zero (Ideal.Quotient.mk (vanishingIdeal ω A))

@[simp] lemma mk_one (ω : Ultrafilter I) : mk ω (1 : CStarLpProduct A) = 1 :=
  map_one (Ideal.Quotient.mk (vanishingIdeal ω A))

@[simp] lemma mk_add (ω : Ultrafilter I) (x y : CStarLpProduct A) :
    mk ω (x + y) = mk ω x + mk ω y := map_add (Ideal.Quotient.mk (vanishingIdeal ω A)) x y

@[simp] lemma mk_neg (ω : Ultrafilter I) (x : CStarLpProduct A) : mk ω (-x) = -mk ω x :=
  map_neg (Ideal.Quotient.mk (vanishingIdeal ω A)) x

@[simp] lemma mk_sub (ω : Ultrafilter I) (x y : CStarLpProduct A) :
    mk ω (x - y) = mk ω x - mk ω y := map_sub (Ideal.Quotient.mk (vanishingIdeal ω A)) x y

@[simp] lemma mk_mul (ω : Ultrafilter I) (x y : CStarLpProduct A) :
    mk ω (x * y) = mk ω x * mk ω y := map_mul (Ideal.Quotient.mk (vanishingIdeal ω A)) x y

@[simp] lemma mk_smul (ω : Ultrafilter I) (c : ℂ) (x : CStarLpProduct A) :
    mk ω (c • x) = c • mk ω x := Submodule.Quotient.mk_smul (vanishingIdeal ω A) c x

@[simp] lemma mk_star (ω : Ultrafilter I) (x : CStarLpProduct A) :
    mk ω (star x) = star (mk ω x) := rfl

@[simp] lemma mk_algebraMap (ω : Ultrafilter I) (c : ℂ) :
    mk ω (algebraMap ℂ (CStarLpProduct A) c) = algebraMap ℂ (CStarUltraproduct ω A) c := rfl

lemma mk_sum {ι : Type*} (ω : Ultrafilter I) (s : Finset ι) (f : ι → CStarLpProduct A) :
    mk ω (∑ j ∈ s, f j) = ∑ j ∈ s, mk ω (f j) :=
  map_sum (Ideal.Quotient.mk (vanishingIdeal ω A)) f s

@[simp] lemma mk_eq_zero_iff (ω : Ultrafilter I) (x : CStarLpProduct A) :
    mk ω x = 0 ↔ ultralimitNorm ω x = 0 := Ideal.Quotient.eq_zero_iff_mem

@[simp] lemma mk_eq_iff (ω : Ultrafilter I) (x y : CStarLpProduct A) :
    mk ω x = mk ω y ↔ ultralimitNorm ω (x - y) = 0 := by
  rw [← sub_eq_zero, ← mk_sub, mk_eq_zero_iff]

/-- For any $x \in \prod_{i \in I}^{\ell^\infty} A_i$ and $\varepsilon > 0$, truncating $x$ to the
set $\{ i \in I \mid \|x_i\| < \|x\|_\omega + \varepsilon \} \in \omega$ produces an equivalent
representative $y$ with $\|y\|_\infty \le \|x\|_\omega + \varepsilon$. -/
lemma exists_rep_norm_le_ultralimitNorm_add (ω : Ultrafilter I) (x : CStarLpProduct A) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ y : CStarLpProduct A, mk ω y = mk ω x ∧ ‖y‖ ≤ ultralimitNorm ω x + ε := by
  classical
  let S : Set I := { i : I | ‖x i‖ < ultralimitNorm ω x + ε }
  have hS : S ∈ ω :=
    (tendsto_norm_ultralimitNorm ω x).eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))
  have h_bound_nonneg : 0 ≤ ultralimitNorm ω x + ε :=
    add_nonneg (ultralimitNorm_nonneg ω x) hε.le
  have hy_bound : ∀ i : I, ‖(if i ∈ S then x i else 0 : A i)‖ ≤ ultralimitNorm ω x + ε := by
    intro i
    split_ifs with hi
    · exact le_of_lt hi
    · simpa using h_bound_nonneg
  let y : CStarLpProduct A :=
    CStarLpProduct.ofFun (fun i ↦ if i ∈ S then x i else 0) ⟨ultralimitNorm ω x + ε, hy_bound⟩
  refine ⟨y, ?_, CStarLpProduct.norm_le_of_forall_le h_bound_nonneg hy_bound⟩
  rw [mk_eq_iff, ultralimitNorm_eq_iff_tendsto]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hS] with i hi
  simp [y, hi]

/-- **Quotient Norm Formula for C*-Ultraproducts**: the quotient norm of $[x]_\omega \in
\prod_\omega A_i$ equals the ultralimit $\lim_{i \to \omega} \|x_i\|$. -/
@[simp]
theorem norm_mk (ω : Ultrafilter I) (x : CStarLpProduct A) :
    ‖mk ω x‖ = ultralimitNorm ω x := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hy_eq, hy_norm⟩ := exists_rep_norm_le_ultralimitNorm_add ω x hε
    rw [← hy_eq]
    exact (Submodule.Quotient.norm_mk_le (vanishingIdeal ω A) y).trans hy_norm
  · refine (QuotientAddGroup.le_norm_iff (S := (vanishingIdeal ω A).toAddSubgroup)
        (x := mk ω x)).mpr fun m hm ↦ ?_
    have hxm : m - x ∈ vanishingIdeal ω A :=
      (Submodule.Quotient.eq (vanishingIdeal ω A)).mp hm
    calc
      ultralimitNorm ω x = ultralimitNorm ω (x + (m - x)) :=
        (ultralimitNorm_add_eq_of_mem_vanishingIdeal ω x hxm).symm
      _ = ultralimitNorm ω m := by rw [add_sub_cancel]
      _ ≤ ‖m‖ := ultralimitNorm_le_norm ω m

/-- The seminormed ring structure on the C*-ultraproduct $\prod_\omega A_i$. -/
noncomputable instance instSeminormedRing : SeminormedRing (CStarUltraproduct ω A) where
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le q₁ q₂ := by
    obtain ⟨x, rfl⟩ := mk_surjective ω q₁
    obtain ⟨y, rfl⟩ := mk_surjective ω q₂
    rw [← mk_mul, norm_mk, norm_mk, norm_mk]
    exact ultralimitNorm_mul_le ω x y

/-- The normed ring structure on the C*-ultraproduct $\prod_\omega A_i$. -/
noncomputable instance instNormedRing : NormedRing (CStarUltraproduct ω A) :=
  { instSeminormedRing, Submodule.Quotient.normedAddCommGroup (vanishingIdeal ω A) with }

/-- The $*$-ring structure on the C*-ultraproduct $\prod_\omega A_i$. -/
noncomputable instance instStarRing : StarRing (CStarUltraproduct ω A) where
  star_involutive q := by
    obtain ⟨x, rfl⟩ := mk_surjective ω q
    rw [← mk_star, ← mk_star, star_star]
  star_mul q₁ q₂ := by
    obtain ⟨x, rfl⟩ := mk_surjective ω q₁
    obtain ⟨y, rfl⟩ := mk_surjective ω q₂
    rw [← mk_mul, ← mk_star, star_mul, mk_mul, mk_star, mk_star]
  star_add q₁ q₂ := by
    obtain ⟨x, rfl⟩ := mk_surjective ω q₁
    obtain ⟨y, rfl⟩ := mk_surjective ω q₂
    rw [← mk_add, ← mk_star, star_add, mk_add, mk_star, mk_star]

/-- The C*-ring structure on the C*-ultraproduct $\prod_\omega A_i$. -/
noncomputable instance instCStarRing : CStarRing (CStarUltraproduct ω A) where
  norm_mul_self_le q := by
    obtain ⟨x, rfl⟩ := mk_surjective ω q
    rw [← mk_star, ← mk_mul, norm_mk, norm_mk, ultralimitNorm_star_mul_self, sq]

/-- The $*$-module structure over $\mathbb{C}$ on the C*-ultraproduct $\prod_\omega A_i$. -/
noncomputable instance instStarModule : StarModule ℂ (CStarUltraproduct ω A) where
  star_smul c q := by
    obtain ⟨x, rfl⟩ := mk_surjective ω q
    rw [← mk_smul, ← mk_star, star_smul, mk_smul, mk_star]

/-- The normed $\mathbb{C}$-algebra structure on the C*-ultraproduct $\prod_\omega A_i$. -/
noncomputable instance instNormedAlgebra : NormedAlgebra ℂ (CStarUltraproduct ω A) :=
  { Submodule.Quotient.normedSpace (vanishingIdeal ω A) ℂ, Ideal.Quotient.algebra ℂ with }

/-- The unital C*-algebra structure on the C*-ultraproduct $\prod_\omega A_i$. -/
noncomputable instance instCStarAlgebra : CStarAlgebra (CStarUltraproduct ω A) where

/-- The unital commutative C*-algebra structure on the C*-ultraproduct $\prod_\omega B_i$ of a
family of commutative unital C*-algebras. -/
noncomputable instance instCommCStarAlgebra {B : I → Type*} [∀ i, CommCStarAlgebra (B i)] :
    CommCStarAlgebra (CStarUltraproduct ω B) where
  mul_comm q₁ q₂ := by
    obtain ⟨x, rfl⟩ := mk_surjective ω q₁
    obtain ⟨y, rfl⟩ := mk_surjective ω q₂
    rw [← mk_mul, ← mk_mul, mul_comm]

variable (ω A) in
/-- The canonical quotient unital $*$-algebra homomorphism
$\prod_{i \in I}^{\ell^\infty} A_i \to \prod_\omega A_i$ sending a bounded family $x$ to its
equivalence class $[x]_\omega$. -/
noncomputable def quotientStarAlgHom : CStarLpProduct A →⋆ₐ[ℂ] CStarUltraproduct ω A :=
  { Ideal.Quotient.mkₐ ℂ (vanishingIdeal ω A) with map_star' := mk_star ω }

lemma quotientStarAlgHom_apply (ω : Ultrafilter I) (x : CStarLpProduct A) :
    quotientStarAlgHom ω A x = mk ω x := rfl

@[simp] lemma norm_quotientStarAlgHom (ω : Ultrafilter I) (x : CStarLpProduct A) :
    ‖quotientStarAlgHom ω A x‖ = ultralimitNorm ω x := norm_mk ω x

lemma tendsto_norm_quotientStarAlgHom (ω : Ultrafilter I) (x : CStarLpProduct A) :
    Tendsto (fun i ↦ ‖x i‖) ω (𝓝 ‖quotientStarAlgHom ω A x‖) := by
  rw [norm_quotientStarAlgHom]; exact tendsto_norm_ultralimitNorm ω x

variable (ω A) in
/-- The canonical quotient $*$-homomorphism `quotientStarAlgHom ω A` is surjective. -/
theorem quotientStarAlgHom_surjective : Function.Surjective (quotientStarAlgHom ω A) :=
  mk_surjective ω

/-- For any element $a$ in a unital C*-algebra, rescaling $a$ by $(\max(\|a\|, 1))^{-1}$ yields an
element of norm at most $1$. -/
lemma norm_inv_max_norm_one_smul_le (A₀ : Type*) [CStarAlgebra A₀] (a : A₀) :
    ‖((max ‖a‖ 1)⁻¹ : ℝ) • a‖ ≤ 1 := by
  have h_pos : 0 < max ‖a‖ 1 := lt_max_of_lt_right zero_lt_one
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h_pos.le)]
  exact inv_mul_le_one_of_le₀ (le_max_left ‖a‖ 1) h_pos.le

private lemma norm_sub_inv_max_norm_one_smul (A₀ : Type*) [CStarAlgebra A₀] (a : A₀) :
    ‖a - ((max ‖a‖ 1)⁻¹ : ℝ) • a‖ = max ‖a‖ 1 - 1 := by
  rcases le_or_gt ‖a‖ 1 with ha | ha
  · rw [max_eq_right ha, inv_one, one_smul, sub_self, norm_zero, sub_self]
  · have h_pos : 0 < ‖a‖ := zero_lt_one.trans ha
    have h_sub : a - (‖a‖⁻¹ : ℝ) • a = (1 - ‖a‖⁻¹ : ℝ) • a := by rw [sub_smul, one_smul]
    have h_nonneg : 0 ≤ 1 - ‖a‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ha.le)
    rw [max_eq_left ha.le, h_sub, norm_smul, Real.norm_of_nonneg h_nonneg, sub_mul, one_mul,
      inv_mul_cancel₀ h_pos.ne']

/-- **Unit-Ball Lifting Lemma**: every element $q \in \prod_\omega A_i$ with $\|q\| \le 1$ admits a
representative $x \in \prod_{i \in I}^{\ell^\infty} A_i$ such that `mk ω x = q` and $\|x_i\| \le 1$
for all $i \in I$. -/
theorem exists_rep_norm_le_one {q : CStarUltraproduct ω A} (hq : ‖q‖ ≤ 1) :
    ∃ x : CStarLpProduct A, mk ω x = q ∧ ∀ i : I, ‖x i‖ ≤ 1 := by
  obtain ⟨x₀, rfl⟩ := mk_surjective ω q
  rw [norm_mk] at hq
  have hx_bound : ∀ i : I, ‖((max ‖x₀ i‖ 1)⁻¹ : ℝ) • x₀ i‖ ≤ 1 :=
    fun i ↦ norm_inv_max_norm_one_smul_le (A i) (x₀ i)
  let x : CStarLpProduct A :=
    CStarLpProduct.ofFun (fun i ↦ ((max ‖x₀ i‖ 1)⁻¹ : ℝ) • x₀ i) ⟨1, hx_bound⟩
  refine ⟨x, ?_, hx_bound⟩
  rw [eq_comm, mk_eq_iff, ultralimitNorm_eq_iff_tendsto]
  have h_diff : (fun i ↦ ‖(x₀ - x) i‖) = fun i ↦ max ‖x₀ i‖ 1 - 1 := by
    ext i; exact norm_sub_inv_max_norm_one_smul (A i) (x₀ i)
  rw [h_diff]
  have h_lim : max (ultralimitNorm ω x₀) 1 - 1 = 0 := by rw [max_eq_right hq, sub_self]
  rw [← h_lim]
  exact ((tendsto_norm_ultralimitNorm ω x₀).max tendsto_const_nhds).sub tendsto_const_nhds

section Functoriality

private lemma mapStarAlgHom_mem_vanishingIdeal {B : I → Type*} [∀ i, CStarAlgebra (B i)]
    (φ : ∀ i, A i →⋆ₐ[ℂ] B i) {x : CStarLpProduct A} (hx : x ∈ vanishingIdeal ω A) :
    CStarLpProduct.mapStarAlgHom φ x ∈ vanishingIdeal ω B := by
  rw [mem_vanishingIdeal_iff] at hx ⊢
  refine le_antisymm ?_ (ultralimitNorm_nonneg ω (CStarLpProduct.mapStarAlgHom φ x))
  rw [← hx]
  exact le_of_tendsto_of_tendsto (tendsto_norm_ultralimitNorm ω (CStarLpProduct.mapStarAlgHom φ x))
    (tendsto_norm_ultralimitNorm ω x)
    (Eventually.of_forall fun i ↦ NonUnitalStarAlgHom.norm_apply_le (φ i) (x i))

variable (ω) in
/-- The functorial unital $*$-algebra homomorphism $\prod_\omega A_i \to \prod_\omega B_i$ induced
by a family of unital $*$-algebra homomorphisms $\varphi_i : A_i \to B_i$. -/
noncomputable def mapStarAlgHom {B : I → Type*} [∀ i, CStarAlgebra (B i)]
    (φ : ∀ i, A i →⋆ₐ[ℂ] B i) :
    CStarUltraproduct ω A →⋆ₐ[ℂ] CStarUltraproduct ω B :=
  { Ideal.Quotient.liftₐ (vanishingIdeal ω A)
      ((Ideal.Quotient.mkₐ ℂ (vanishingIdeal ω B)).comp
        (CStarLpProduct.mapStarAlgHom φ).toAlgHom)
      fun _ hx ↦ by
        rw [AlgHom.coe_comp, Ideal.Quotient.mkₐ_eq_mk, Function.comp_apply,
          Ideal.Quotient.eq_zero_iff_mem]
        exact mapStarAlgHom_mem_vanishingIdeal φ hx with
    map_star' q := by
      obtain ⟨x, rfl⟩ := mk_surjective ω q
      rw [← mk_star]
      change mk ω (CStarLpProduct.mapStarAlgHom φ (star x)) =
        star (mk ω (CStarLpProduct.mapStarAlgHom φ x))
      rw [map_star, mk_star] }

@[simp] lemma mapStarAlgHom_mk {B : I → Type*} [∀ i, CStarAlgebra (B i)]
    (φ : ∀ i, A i →⋆ₐ[ℂ] B i) (x : CStarLpProduct A) :
    mapStarAlgHom ω φ (mk ω x) = mk ω (CStarLpProduct.mapStarAlgHom φ x) := rfl

lemma mapStarAlgHom_comp_quotientStarAlgHom {B : I → Type*} [∀ i, CStarAlgebra (B i)]
    (φ : ∀ i, A i →⋆ₐ[ℂ] B i) :
    (mapStarAlgHom ω φ).comp (quotientStarAlgHom ω A) =
      (quotientStarAlgHom ω B).comp (CStarLpProduct.mapStarAlgHom φ) := by ext; rfl

@[simp] lemma mapStarAlgHom_id (ω : Ultrafilter I) :
    mapStarAlgHom ω (fun i : I ↦ StarAlgHom.id ℂ (A i)) =
      StarAlgHom.id ℂ (CStarUltraproduct ω A) := by
  ext q; obtain ⟨x, rfl⟩ := mk_surjective ω q; simp

@[simp] lemma mapStarAlgHom_comp (ω : Ultrafilter I) {B C : I → Type*}
    [∀ i, CStarAlgebra (B i)] [∀ i, CStarAlgebra (C i)]
    (ψ : ∀ i, B i →⋆ₐ[ℂ] C i) (φ : ∀ i, A i →⋆ₐ[ℂ] B i) :
    (mapStarAlgHom ω ψ).comp (mapStarAlgHom ω φ) =
      mapStarAlgHom ω (fun i ↦ (ψ i).comp (φ i)) := by
  ext q; obtain ⟨x, rfl⟩ := mk_surjective ω q
  change mk ω (CStarLpProduct.mapStarAlgHom ψ (CStarLpProduct.mapStarAlgHom φ x)) =
    mk ω (CStarLpProduct.mapStarAlgHom (fun i ↦ (ψ i).comp (φ i)) x)
  rw [← StarAlgHom.comp_apply, CStarLpProduct.mapStarAlgHom_comp]

variable (ω) in
/-- If $\varphi_i : A_i \to B_i$ is a family of surjective unital $*$-homomorphisms between unital
C*-algebras, then `mapStarAlgHom ω φ : CStarUltraproduct ω A →⋆ₐ[ℂ] CStarUltraproduct ω B` is
surjective. -/
theorem mapStarAlgHom_surjective {B : I → Type*} [∀ i, CStarAlgebra (B i)]
    {φ : ∀ i, A i →⋆ₐ[ℂ] B i} (hφ : ∀ i, Function.Surjective (φ i)) :
    Function.Surjective (mapStarAlgHom ω φ) := by
  intro q; obtain ⟨y, rfl⟩ := mk_surjective ω q
  obtain ⟨x, rfl⟩ := CStarLpProduct.mapStarAlgHom_surjective hφ y
  exact ⟨mk ω x, rfl⟩

variable (ω) in
/-- A family of unital $*$-isomorphisms $e_i : A_i \simeq_{\star\mathrm{alg}} B_i$ induces a
canonical unital $*$-isomorphism $\prod_\omega A_i \simeq_{\star\mathrm{alg}} \prod_\omega B_i$. -/
noncomputable def starAlgEquivCongr {B : I → Type*} [∀ i, CStarAlgebra (B i)]
    (e : ∀ i, A i ≃⋆ₐ[ℂ] B i) :
    CStarUltraproduct ω A ≃⋆ₐ[ℂ] CStarUltraproduct ω B :=
  let fwd := mapStarAlgHom ω (fun i ↦ (e i).toStarAlgHom)
  { fwd with
    invFun := mapStarAlgHom ω (fun i ↦ (e i).symm.toStarAlgHom)
    left_inv q := by
      obtain ⟨x, rfl⟩ := mk_surjective ω q
      change mk ω (CStarLpProduct.mapStarAlgHom (fun i ↦ (e i).symm.toStarAlgHom)
        (CStarLpProduct.mapStarAlgHom (fun i ↦ (e i).toStarAlgHom) x)) = mk ω x
      congr 1; ext i; exact (e i).symm_apply_apply (x i)
    right_inv q := by
      obtain ⟨y, rfl⟩ := mk_surjective ω q
      change mk ω (CStarLpProduct.mapStarAlgHom (fun i ↦ (e i).toStarAlgHom)
        (CStarLpProduct.mapStarAlgHom (fun i ↦ (e i).symm.toStarAlgHom) y)) = mk ω y
      congr 1; ext i; exact (e i).apply_symm_apply (y i)
    map_smul' := map_smul fwd }

@[simp] lemma starAlgEquivCongr_mk {B : I → Type*} [∀ i, CStarAlgebra (B i)]
    (e : ∀ i, A i ≃⋆ₐ[ℂ] B i) (x : CStarLpProduct A) :
    starAlgEquivCongr ω e (mk ω x) =
      mk ω (CStarLpProduct.mapStarAlgHom (fun i ↦ (e i).toStarAlgHom) x) := rfl

@[simp] lemma starAlgEquivCongr_symm {B : I → Type*} [∀ i, CStarAlgebra (B i)]
    (e : ∀ i, A i ≃⋆ₐ[ℂ] B i) :
    (starAlgEquivCongr ω e).symm = starAlgEquivCongr ω (fun i ↦ (e i).symm) := rfl

end Functoriality

section PrincipalUltrafilter

/-- For a principal ultrafilter `pure i₀`, the C*-ultraproduct $\prod_{\mathrm{pure}\, i_0} A_i$ is
canonically $*$-isomorphic to the factor $A_{i_0}$. -/
noncomputable def principalEquiv (i₀ : I) :
    CStarUltraproduct (pure i₀) A ≃⋆ₐ[ℂ] A i₀ :=
  let fwd : CStarUltraproduct (pure i₀) A →ₐ[ℂ] A i₀ :=
    Ideal.Quotient.liftₐ (vanishingIdeal (pure i₀) A)
      (CStarLpProduct.projStarAlgHom i₀).toAlgHom fun x hx ↦ by
        rw [mem_vanishingIdeal_iff, ultralimitNorm_pure, norm_eq_zero] at hx
        exact hx
  let single (a : A i₀) : CStarLpProduct A :=
    let _ : DecidableEq I := Classical.decEq I
    CStarLpProduct.ofFun (fun i ↦ if h : i = i₀ then h ▸ a else 0)
      ⟨‖a‖, fun i ↦ by
        split_ifs with h
        · subst h; exact le_rfl
        · simp⟩
  have hsingle (a : A i₀) : single a i₀ = a := by dsimp [single]; simp
  { fwd with
    invFun := fun a ↦ mk (pure i₀) (single a)
    left_inv q := by
      obtain ⟨x, rfl⟩ := mk_surjective (pure i₀) q
      change mk (pure i₀) (single (x i₀)) = mk (pure i₀) x
      rw [mk_eq_iff, ultralimitNorm_pure, CStarLpProduct.sub_apply, hsingle, sub_self, norm_zero]
    right_inv a := hsingle a
    map_smul' := map_smul fwd
    map_star' q := by
      obtain ⟨x, rfl⟩ := mk_surjective (pure i₀) q
      rfl }

@[simp] lemma principalEquiv_mk (i₀ : I) (x : CStarLpProduct A) :
    principalEquiv i₀ (mk (pure i₀) x) = x i₀ := rfl

@[simp] lemma principalEquiv_symm_apply (i₀ : I) (x : CStarLpProduct A) :
    (principalEquiv i₀).symm (x i₀) = mk (pure i₀) x :=
  (principalEquiv i₀).symm_apply_apply (mk (pure i₀) x)

lemma principalEquiv_comp_quotientStarAlgHom (i₀ : I) :
    (principalEquiv (A := A) i₀).toStarAlgHom.comp (quotientStarAlgHom (pure i₀) A) =
      CStarLpProduct.projStarAlgHom i₀ := by ext; rfl

end PrincipalUltrafilter

end CStarUltraproduct

namespace CStarUltrapower

variable {I : Type*} (ω : Ultrafilter I) (A : Type*) [CStarAlgebra A]

/-- The diagonal unital $*$-algebra homomorphism $A \to A^\omega$ sending $a \in A$ to the
equivalence class of the constant family $i \mapsto a$. -/
noncomputable def diagStarAlgHom : A →⋆ₐ[ℂ] CStarUltrapower ω A :=
  (CStarUltraproduct.quotientStarAlgHom ω (fun _ : I ↦ A)).comp (CStarLpProduct.diagStarAlgHom I A)

variable {A} in
lemma diagStarAlgHom_apply (a : A) :
    diagStarAlgHom ω A a = CStarUltraproduct.mk ω (CStarLpProduct.diagStarAlgHom I A a) := rfl

variable {A} in
@[simp] lemma norm_diagStarAlgHom (a : A) : ‖diagStarAlgHom ω A a‖ = ‖a‖ := by
  rw [diagStarAlgHom_apply, CStarUltraproduct.norm_mk, ultralimitNorm_eq_iff_tendsto]; simp

/-- The diagonal embedding $A \to A^\omega$ into a C*-ultrapower is an isometry. -/
theorem isometry_diagStarAlgHom : Isometry (diagStarAlgHom ω A) :=
  AddMonoidHomClass.isometry_of_norm (diagStarAlgHom ω A) fun a ↦ norm_diagStarAlgHom ω a

/-- The diagonal embedding $A \to A^\omega$ into a C*-ultrapower is injective. -/
theorem injective_diagStarAlgHom : Function.Injective (diagStarAlgHom ω A) :=
  (isometry_diagStarAlgHom ω A).injective

end CStarUltrapower

end CStarUltraproductAlgebra

section NonprincipalUltrafilters

/-- An ultrafilter $\omega$ on an index type $I$ is nonprincipal if it is not equal to `pure i` for
any $i \in I$. -/
def IsNonprincipal {I : Type*} (ω : Ultrafilter I) : Prop :=
  ∀ i : I, ω ≠ pure i

@[simp] lemma isNonprincipal_iff {I : Type*} {ω : Ultrafilter I} :
    IsNonprincipal ω ↔ ∀ i : I, ω ≠ pure i := Iff.rfl

lemma not_isNonprincipal_pure {I : Type*} (i : I) : ¬ IsNonprincipal (pure i) :=
  fun h ↦ h i rfl

/-- An ultrafilter $\omega$ on $I$ is nonprincipal if and only if it refines the cofinite filter on
$I$. -/
theorem isNonprincipal_iff_le_cofinite {I : Type*} {ω : Ultrafilter I} :
    IsNonprincipal ω ↔ (ω : Filter I) ≤ Filter.cofinite := by
  constructor
  · intro h
    rcases Ultrafilter.le_cofinite_or_eq_pure ω with hle | ⟨i, hi⟩
    · exact hle
    · exact (h i hi).elim
  · intro hle i hi
    have hmem : ({i} : Set I)ᶜ ∈ ω := hle (Set.finite_singleton i).compl_mem_cofinite
    rw [hi, Ultrafilter.mem_pure] at hmem
    exact hmem rfl

/-- The hyperfilter on any infinite type is a nonprincipal ultrafilter. -/
theorem isNonprincipal_hyperfilter (I : Type*) [Infinite I] :
    IsNonprincipal (Filter.hyperfilter I) :=
  isNonprincipal_iff_le_cofinite.mpr Filter.hyperfilter_le_cofinite

/-- There exists a nonprincipal ultrafilter on $\mathbb{N}$. -/
theorem exists_isNonprincipal_nat : ∃ ω : Ultrafilter ℕ, IsNonprincipal ω :=
  ⟨Filter.hyperfilter ℕ, isNonprincipal_hyperfilter ℕ⟩

/-- There exists a principal (non-nonprincipal) ultrafilter on $\mathbb{N}$. -/
theorem exists_not_isNonprincipal_nat : ∃ ω : Ultrafilter ℕ, ¬ IsNonprincipal ω :=
  ⟨pure 0, not_isNonprincipal_pure 0⟩

end NonprincipalUltrafilters

section MatrixUltraproducts

open scoped ComplexOrder

/-- Square complex matrices $M_n(\mathbb{C})$ equipped with the operator norm form a unital
C*-algebra. -/
noncomputable instance instCStarAlgebraCStarMatrixComplex {n : Type*} [Fintype n] [DecidableEq n] :
    CStarAlgebra (CStarMatrix n n ℂ) :=
  CStarMatrix.instCStarAlgebra

/-- The matrix C*-algebra ultraproduct $\prod_\omega M_{n+1}(\mathbb{C})$ along an ultrafilter
$\omega$ on $\mathbb{N}$. -/
abbrev MatrixUltraproduct (ω : Ultrafilter ℕ) : Type :=
  CStarUltraproduct ω (fun n : ℕ ↦ CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)

/-- For a principal ultrafilter `pure n` on $\mathbb{N}$, `MatrixUltraproduct (pure n)` is
canonically unital $*$-isomorphic to $M_{n+1}(\mathbb{C})$. -/
noncomputable def matrixUltraproductPureEquiv (n : ℕ) :
    MatrixUltraproduct (pure n) ≃⋆ₐ[ℂ] CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  CStarUltraproduct.principalEquiv n

@[simp] lemma matrixUltraproductPureEquiv_mk (n : ℕ)
    (x : CStarLpProduct (fun m : ℕ ↦ CStarMatrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :
    matrixUltraproductPureEquiv n (CStarUltraproduct.mk (pure n) x) = x n := rfl

end MatrixUltraproducts

section NonVacuity

/-- Non-vacuity witness: the C*-ultrapower $\mathbb{C}^\omega$ is nontrivial for every ultrafilter
$\omega$. -/
theorem nontrivial_cstarUltrapower_complex {I : Type*} (ω : Ultrafilter I) :
    Nontrivial (CStarUltrapower ω ℂ) :=
  (CStarUltrapower.injective_diagStarAlgHom ω ℂ).nontrivial

/-- Non-vacuity witness: the matrix ultraproduct $\prod_\omega M_{n+1}(\mathbb{C})$ is nontrivial
for every ultrafilter $\omega$ on $\mathbb{N}$. -/
theorem nontrivial_matrixUltraproduct (ω : Ultrafilter ℕ) :
    Nontrivial (MatrixUltraproduct ω) := by
  refine ⟨0, 1, fun h ↦ ?_⟩
  have hnorm : ‖(1 : MatrixUltraproduct ω)‖ = 1 := by
    rw [← CStarUltraproduct.mk_one ω, CStarUltraproduct.norm_mk, ultralimitNorm_eq_iff_tendsto]
    have hone : (fun n : ℕ ↦ ‖(1 : CStarLpProduct
        (fun m : ℕ ↦ CStarMatrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) n‖) = fun _ ↦ (1 : ℝ) := by
      ext n; rw [CStarLpProduct.one_apply, norm_one]
    rw [hone]
    exact tendsto_const_nhds
  rw [← h, norm_zero] at hnorm
  exact zero_ne_one hnorm

end NonVacuity

end CStarAlgebra

end

public section

open Filter
open scoped Topology

namespace CStarAlgebra

section MatrixUltraproductEquiv

private lemma cstarLpProduct_sum_apply {ι I : Type*} {A : I → Type*} [∀ i, CStarAlgebra (A i)]
    (s : Finset ι) (f : ι → CStarLpProduct A) (i : I) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

open scoped WithCStarModule in
private lemma cstarMatrix_norm_le_sum {m n B : Type*} [Fintype m] [Fintype n]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (M : CStarMatrix m n B) :
    ‖M‖ ≤ ∑ j, ∑ i, ‖M i j‖ := by
  rw [CStarMatrix.norm_def]
  refine (CStarMatrix.toCLM M).opNorm_le_bound (by positivity) fun v ↦ ?_
  simp only [CStarMatrix.toCLM_apply_eq_sum, Finset.sum_mul]
  refine (WithCStarModule.pi_norm_le_sum_norm _).trans ?_
  gcongr with j _
  refine (norm_sum_le _ _).trans ?_
  gcongr with i _
  refine (norm_mul_le _ _).trans ?_
  rw [mul_comm]
  gcongr
  exact WithCStarModule.norm_apply_le_norm v i

variable {I : Type*} (ω : Ultrafilter I)
variable (A : I → Type*) [∀ i, CStarAlgebra (A i)]
variable [∀ i, PartialOrder (A i)] [∀ i, StarOrderedRing (A i)]

private noncomputable def entryLp {k : ℕ}
    (y : CStarLpProduct (fun i ↦ CStarMatrix (Fin k) (Fin k) (A i))) (p q : Fin k) :
    CStarLpProduct A :=
  CStarLpProduct.ofFun (fun i ↦ y i p q)
    ⟨‖y‖, fun i ↦ CStarMatrix.norm_entry_le_norm.trans (CStarLpProduct.norm_apply_le y i)⟩

private lemma entryLp_apply {k : ℕ}
    (y : CStarLpProduct (fun i ↦ CStarMatrix (Fin k) (Fin k) (A i))) (p q : Fin k) (i : I) :
    entryLp A y p q i = y i p q :=
  rfl

private noncomputable def lpMatrixToMatrixUltraproduct (k : ℕ) :
    CStarLpProduct (fun i ↦ CStarMatrix (Fin k) (Fin k) (A i)) →⋆ₐ[ℂ]
      CStarMatrix (Fin k) (Fin k) (CStarUltraproduct ω A) where
  toFun y := CStarMatrix.ofMatrix (Matrix.of fun p q ↦ CStarUltraproduct.mk ω (entryLp A y p q))
  map_one' := by
    ext p q
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.one_apply]
    split_ifs with h
    · rw [← CStarUltraproduct.mk_one ω]; congr 1; ext i; simp [entryLp_apply, h]
    · rw [← CStarUltraproduct.mk_zero ω]; congr 1; ext i; simp [entryLp_apply, h]
  map_mul' y₁ y₂ := by
    ext p q
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply,
      ← CStarUltraproduct.mk_mul, ← CStarUltraproduct.mk_sum]
    congr 1; ext i
    rw [entryLp_apply, CStarLpProduct.mul_apply, CStarMatrix.mul_apply, cstarLpProduct_sum_apply]
    rfl
  map_zero' := by
    ext p q
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.zero_apply,
      ← CStarUltraproduct.mk_zero ω]
    congr 1
  map_add' y₁ y₂ := by
    ext p q
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.add_apply,
      ← CStarUltraproduct.mk_add]
    congr 1
  commutes' c := by
    ext p q
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.algebraMap_apply]
    split_ifs with h
    · rw [← CStarUltraproduct.mk_algebraMap ω]; congr 1; ext i
      simp [entryLp_apply, CStarMatrix.algebraMap_apply, h]
    · rw [← CStarUltraproduct.mk_zero ω]; congr 1; ext i
      simp [entryLp_apply, CStarMatrix.algebraMap_apply, h]
  map_star' y := by
    ext p q
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.star_apply,
      ← CStarUltraproduct.mk_star]
    congr 1

private lemma lpMatrixToMatrixUltraproduct_vanishes (k : ℕ)
    {y : CStarLpProduct (fun i ↦ CStarMatrix (Fin k) (Fin k) (A i))}
    (hy : y ∈ vanishingIdeal ω (fun i ↦ CStarMatrix (Fin k) (Fin k) (A i))) :
    lpMatrixToMatrixUltraproduct ω A k y = 0 := by
  rw [mem_vanishingIdeal_iff] at hy
  ext p q
  simp only [lpMatrixToMatrixUltraproduct, StarAlgHom.coe_mk', AlgHom.coe_mk, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
    CStarMatrix.zero_apply, CStarUltraproduct.mk_eq_zero_iff]
  refine le_antisymm ?_ (ultralimitNorm_nonneg ω (entryLp A y p q))
  rw [← hy]
  exact le_of_tendsto_of_tendsto (tendsto_norm_ultralimitNorm ω (entryLp A y p q))
    (tendsto_norm_ultralimitNorm ω y) (Eventually.of_forall fun _ ↦ CStarMatrix.norm_entry_le_norm)

private noncomputable def ultraproductMatrixToMatrixUltraproduct (k : ℕ) :
    CStarUltraproduct ω (fun i ↦ CStarMatrix (Fin k) (Fin k) (A i)) →⋆ₐ[ℂ]
      CStarMatrix (Fin k) (Fin k) (CStarUltraproduct ω A) :=
  { Ideal.Quotient.liftₐ (vanishingIdeal ω (fun i ↦ CStarMatrix (Fin k) (Fin k) (A i)))
      (lpMatrixToMatrixUltraproduct ω A k).toAlgHom
      fun _ hy ↦ lpMatrixToMatrixUltraproduct_vanishes ω A k hy with
    map_star' q := by
      obtain ⟨y, rfl⟩ := CStarUltraproduct.mk_surjective ω q
      rw [← CStarUltraproduct.mk_star]
      exact map_star (lpMatrixToMatrixUltraproduct ω A k) y }

private lemma ultraproductMatrixToMatrixUltraproduct_injective (k : ℕ) :
    Function.Injective (ultraproductMatrixToMatrixUltraproduct ω A k) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨y, rfl⟩ := CStarUltraproduct.mk_surjective ω q
  rw [CStarUltraproduct.mk_eq_zero_iff]
  have hentry : ∀ p q : Fin k, Tendsto (fun i ↦ ‖y i p q‖) ω (𝓝 0) := by
    intro p q
    have h0 : CStarUltraproduct.mk ω (entryLp A y p q) = 0 :=
      congr_arg (fun M : CStarMatrix (Fin k) (Fin k) (CStarUltraproduct ω A) ↦ M p q) hq
    rw [CStarUltraproduct.mk_eq_zero_iff, ultralimitNorm_eq_iff_tendsto] at h0
    exact h0
  have hsum : Tendsto (fun i ↦ ∑ q : Fin k, ∑ p : Fin k, ‖y i p q‖) ω (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun q _ ↦
      tendsto_finsetSum Finset.univ fun p _ ↦ hentry p q
  refine le_antisymm ?_ (ultralimitNorm_nonneg ω y)
  exact le_of_tendsto_of_tendsto (tendsto_norm_ultralimitNorm ω y) hsum
    (Eventually.of_forall fun i ↦ cstarMatrix_norm_le_sum (y i))

private lemma bdd_cstarMatrix_ofMatrix {k : ℕ} (x : Fin k → Fin k → CStarLpProduct A) :
    ∃ C : ℝ, ∀ i : I, ‖CStarMatrix.ofMatrix (Matrix.of fun p q ↦ x p q i)‖ ≤ C := by
  refine ⟨∑ q : Fin k, ∑ p : Fin k, ‖x p q‖, fun i ↦ ?_⟩
  refine (cstarMatrix_norm_le_sum (CStarMatrix.ofMatrix (Matrix.of fun p q ↦ x p q i))).trans ?_
  gcongr with q _ p _
  exact CStarLpProduct.norm_apply_le (x p q) i

private lemma ultraproductMatrixToMatrixUltraproduct_surjective (k : ℕ) :
    Function.Surjective (ultraproductMatrixToMatrixUltraproduct ω A k) := by
  intro M
  have h_lift : ∀ p q : Fin k, ∃ x : CStarLpProduct A, CStarUltraproduct.mk ω x = M p q :=
    fun p q ↦ CStarUltraproduct.mk_surjective ω (M p q)
  choose x hx using h_lift
  let y : CStarLpProduct (fun i ↦ CStarMatrix (Fin k) (Fin k) (A i)) :=
    CStarLpProduct.ofFun (fun i ↦ CStarMatrix.ofMatrix (Matrix.of fun p q ↦ x p q i))
      (bdd_cstarMatrix_ofMatrix A x)
  refine ⟨CStarUltraproduct.mk ω y, ?_⟩
  ext p q
  change CStarUltraproduct.mk ω (entryLp A y p q) = M p q
  have h_eq : entryLp A y p q = x p q := by ext i; rfl
  rw [h_eq, hx p q]

/-- The canonical unital $*$-isomorphism
$M_k(\prod_\omega A_i) \simeq_{\star\mathrm{alg}} \prod_\omega M_k(A_i)$ commuting $k \times k$
C*-matrices with C*-ultraproducts. Since every unital $*$-isomorphism between C*-algebras is an
isometry, this also identifies operator norms of matrices over $\prod_\omega A_i$ with the
ultralimit of coordinate matrix norms. -/
noncomputable def cstarMatrixUltraproductEquiv (k : ℕ) :
    CStarMatrix (Fin k) (Fin k) (CStarUltraproduct ω A) ≃⋆ₐ[ℂ]
      CStarUltraproduct ω (fun i ↦ CStarMatrix (Fin k) (Fin k) (A i)) :=
  (StarAlgEquiv.ofBijective (ultraproductMatrixToMatrixUltraproduct ω A k)
    ⟨ultraproductMatrixToMatrixUltraproduct_injective ω A k,
      ultraproductMatrixToMatrixUltraproduct_surjective ω A k⟩).symm

@[simp]
lemma cstarMatrixUltraproductEquiv_symm_mk_apply {k : ℕ}
    (y : CStarLpProduct (fun i ↦ CStarMatrix (Fin k) (Fin k) (A i))) (p q : Fin k) :
    (cstarMatrixUltraproductEquiv ω A k).symm (CStarUltraproduct.mk ω y) p q =
      CStarUltraproduct.mk ω (CStarLpProduct.ofFun (fun i ↦ y i p q)
        ⟨‖y‖, fun i ↦
          CStarMatrix.norm_entry_le_norm.trans (CStarLpProduct.norm_apply_le y i)⟩) := by
  rfl

lemma cstarMatrixUltraproductEquiv_ofMatrix_mk {k : ℕ}
    (x : Fin k → Fin k → CStarLpProduct A)
    (h : ∃ C : ℝ, ∀ i : I, ‖CStarMatrix.ofMatrix (Matrix.of fun p q ↦ x p q i)‖ ≤ C) :
    cstarMatrixUltraproductEquiv ω A k
        (CStarMatrix.ofMatrix (Matrix.of fun p q ↦ CStarUltraproduct.mk ω (x p q))) =
      CStarUltraproduct.mk ω
        (CStarLpProduct.ofFun (fun i ↦ CStarMatrix.ofMatrix (Matrix.of fun p q ↦ x p q i)) h) := by
  have hsymm : (cstarMatrixUltraproductEquiv ω A k).symm
      (CStarUltraproduct.mk ω
        (CStarLpProduct.ofFun (fun i ↦ CStarMatrix.ofMatrix (Matrix.of fun p q ↦ x p q i)) h)) =
      CStarMatrix.ofMatrix (Matrix.of fun p q ↦ CStarUltraproduct.mk ω (x p q)) := by
    ext p q
    rw [cstarMatrixUltraproductEquiv_symm_mk_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    congr 1
  rw [← hsymm, StarAlgEquiv.apply_symm_apply]

section MatrixNorm

variable [PartialOrder (CStarUltraproduct ω A)] [StarOrderedRing (CStarUltraproduct ω A)]

/-- **Matrix-Norm Ultralimit Formula**: for any $k \times k$ matrix over $\prod_\omega A_i$ with
entry representatives $x_{p,q} \in \prod_{i \in I}^{\ell^\infty} A_i$, its operator norm in
$M_k(\prod_\omega A_i)$ equals the ultralimit $\lim_{i \to \omega} \|(x_{p,q}(i))_{p,q}\|$. -/
theorem norm_cstarMatrix_ofMatrix_mk {k : ℕ} (x : Fin k → Fin k → CStarLpProduct A) :
    ‖CStarMatrix.ofMatrix (Matrix.of fun p q ↦ CStarUltraproduct.mk ω (x p q))‖ =
      limUnder (ω : Filter I) (fun i ↦ ‖CStarMatrix.ofMatrix (Matrix.of fun p q ↦ x p q i)‖) := by
  rw [← StarAlgEquiv.norm_map (cstarMatrixUltraproductEquiv ω A k),
    cstarMatrixUltraproductEquiv_ofMatrix_mk ω A x (bdd_cstarMatrix_ofMatrix A x),
    CStarUltraproduct.norm_mk]
  rfl

/-- For any $k \times k$ matrix over $\prod_\omega A_i$ with entry representatives
$x_{p,q} \in \prod_{i \in I}^{\ell^\infty} A_i$, the coordinate matrix norms
$i \mapsto \|(x_{p,q}(i))_{p,q}\|$ converge along $\omega$ to the operator norm in
$M_k(\prod_\omega A_i)$. -/
theorem tendsto_norm_cstarMatrix_ofMatrix_mk {k : ℕ} (x : Fin k → Fin k → CStarLpProduct A) :
    Tendsto (fun i ↦ ‖CStarMatrix.ofMatrix (Matrix.of fun p q ↦ x p q i)‖) ω
      (𝓝 ‖CStarMatrix.ofMatrix (Matrix.of fun p q ↦ CStarUltraproduct.mk ω (x p q))‖) := by
  rw [← StarAlgEquiv.norm_map (cstarMatrixUltraproductEquiv ω A k),
    cstarMatrixUltraproductEquiv_ofMatrix_mk ω A x (bdd_cstarMatrix_ofMatrix A x),
    CStarUltraproduct.norm_mk]
  exact tendsto_norm_ultralimitNorm ω
    (CStarLpProduct.ofFun (fun i ↦ CStarMatrix.ofMatrix (Matrix.of fun p q ↦ x p q i))
      (bdd_cstarMatrix_ofMatrix A x))

end MatrixNorm

end MatrixUltraproductEquiv

end CStarAlgebra

end

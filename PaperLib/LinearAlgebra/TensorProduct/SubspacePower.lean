module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.TensorPower.Basic

import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Intersection

/-!
# Subspace Tensor Products and Submodule Tensor Powers

This module develops two-factor subspace tensor products
`LinearMap.range (TensorProduct.mapIncl X Y)`
and canonical `n`-fold submodule tensor powers `Submodule.tensorPower W n` inside Mathlib's
homogeneous tensor power `⨂[R]^n V` (`TensorPower R n V`).

Over arbitrary commutative semirings, we establish pure-tensor generation, monotonicity, top/bottom
boundary laws, pushforwards along `PiTensorProduct.map`, `TensorPower.cast`, and
`TauCeti.TensorPower.oneEquiv`, and multiplicative concatenation compatibility with
`TensorPower.mulEquiv`. Over fields, we prove injectivity of `PiTensorProduct.map` for families of
injective linear maps, construct the subspace tensor-power equivalence `Submodule.tensorPowerEquiv`,
derive cardinal and finite dimension formulas, and establish commutation with arbitrary and finite
intersections, finite-sum disjointness for $s \ge |S|$, the sum-inclusion dichotomy for
$n \ge \max(|J|, 1)$, the family equality characterization across all positive degrees, and
coordinate-line witnesses on $K \times K$.

## Main declarations

- `Submodule.rangeMapInclEquiv`, `Submodule.rank_range_mapIncl_lift`,
  `Submodule.rank_range_mapIncl`,
  `Submodule.finrank_range_mapIncl`, `Submodule.exists_linearMap_id_on_of_inf_eq_bot`,
  `Submodule.range_mapIncl_inf_sup_range_mapIncl_eq_bot`, `Submodule.range_mapIncl_inf`:
  two-factor subspace tensor-product equivalence, cardinal and finite dimension formulas, disjoint
  endomorphism projections, two-factor sum-disjointness, and binary intersection commutation.
- `Submodule.tensorPower`, `Submodule.tprod_mem_tensorPower`, `Submodule.tensorPower_mono`,
  `Submodule.tensorPower_zero`, `Submodule.tensorPower_top`, `Submodule.tensorPower_bot_of_pos`,
  `Submodule.finite_tensorPower`, `Submodule.map_tensorPower`,
  `Submodule.map_mulEquiv_range_mapIncl_tensorPower`:
  canonical submodule tensor powers in `⨂[R]^n V`, finite-generation preservation, and
  concatenation along `TensorPower.mulEquiv`.
- `PiTensorProduct.map_injective_of_injective`, `Submodule.tensorPowerEquiv`,
  `TensorPower.rank_eq_lift`, `TensorPower.rank_eq`, `TensorPower.finrank_eq`,
  `Submodule.rank_tensorPower_lift`, `Submodule.rank_tensorPower`, `Submodule.finrank_tensorPower`:
  injectivity of multilinear tensor maps over fields, subspace tensor-power linear equivalence, and
  cardinal and finite dimension formulas.
- `Submodule.tensorPower_iInf`, `Submodule.tensorPower_inf`, `Submodule.tensorPower_biInf`,
  `Submodule.tensorPower_inf_biSup_tensorPower_eq_bot`,
  `Submodule.eq_bot_or_exists_le_of_tensorPower_le_biSup`,
  `Submodule.forall_iSup_tensorPower_eq_iff`,
  `Submodule.tensorPower_prod_fst_inf_snd_eq_bot`, `Submodule.finrank_tensorPower_prod_fst`,
  `Submodule.tensorPower_prod_fst_sup_snd_ne_top`:
  arbitrary and finite intersection commutation, finite-sum disjointness, sum-inclusion dichotomy,
  family equality characterization, and coordinate-line witnesses on $K \times K$.
-/

public section

open scoped TensorProduct

/-! ### Two-factor submodule tensor products -/

section TwoFactorCommSemiring

variable {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]

/-- Monotonicity of `LinearMap.range (TensorProduct.mapIncl X Y)` in both submodule arguments over
a commutative semiring. -/
theorem Submodule.range_mapIncl_mono {X₁ X₂ : Submodule R V} {Y₁ Y₂ : Submodule R W}
    (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    LinearMap.range (TensorProduct.mapIncl X₁ Y₁) ≤
      LinearMap.range (TensorProduct.mapIncl X₂ Y₂) := by
  simp only [TensorProduct.range_mapIncl]
  exact Submodule.map₂_le_map₂ hX hY

/-- The range of `TensorProduct.mapIncl ⊤ ⊤` is the whole tensor product `⊤`. -/
@[simp, grind =]
theorem Submodule.range_mapIncl_top_top :
    LinearMap.range (TensorProduct.mapIncl (⊤ : Submodule R V) (⊤ : Submodule R W)) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact ⟨⟨x, Submodule.mem_top⟩ ⊗ₜ[R] ⟨y, Submodule.mem_top⟩, rfl⟩
  | add x y hx hy => exact Submodule.add_mem _ hx hy

/-- The range of `TensorProduct.mapIncl ⊥ Y` is `⊥`. -/
@[simp, grind =]
theorem Submodule.range_mapIncl_bot_left (Y : Submodule R W) :
    LinearMap.range (TensorProduct.mapIncl (⊥ : Submodule R V) Y) = ⊥ := by
  rw [TensorProduct.range_mapIncl, Submodule.map₂_bot_left]

/-- The range of `TensorProduct.mapIncl X ⊥` is `⊥`. -/
@[simp, grind =]
theorem Submodule.range_mapIncl_bot_right (X : Submodule R V) :
    LinearMap.range (TensorProduct.mapIncl X (⊥ : Submodule R W)) = ⊥ := by
  rw [TensorProduct.range_mapIncl, Submodule.map₂_bot_right]

end TwoFactorCommSemiring

section TwoFactorDivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Over a division ring $K$, if subspaces $X, A \le V$ satisfy $X \sqcap A = \bot$, there exists a
$K$-linear endomorphism $\pi \in \mathrm{End}_K(V)$ fixing $X$ pointwise and vanishing on $A$. -/
theorem Submodule.exists_linearMap_id_on_of_inf_eq_bot {X A : Submodule K V} (h : X ⊓ A = ⊥) :
    ∃ π : Module.End K V, (∀ x ∈ X, π x = x) ∧ (∀ a ∈ A, π a = 0) := by
  have hker : LinearMap.ker (A.mkQ.comp X.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ hx0
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx0
    have hxbot : x ∈ (⊥ : Submodule K V) := h ▸ ⟨hx, hx0⟩
    exact Subtype.ext ((Submodule.mem_bot K).mp hxbot)
  obtain ⟨r, hr⟩ := (A.mkQ.comp X.subtype).exists_leftInverse_of_injective hker
  refine ⟨X.subtype.comp (r.comp A.mkQ), fun x hx ↦ ?_, fun a ha ↦ ?_⟩
  · simpa using congrArg Subtype.val (DFunLike.congr_fun hr ⟨x, hx⟩)
  · simp [(Submodule.Quotient.mk_eq_zero A).mpr ha]

end TwoFactorDivisionRing

section TwoFactorField

universe u v w

variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]
variable {W : Type w} [AddCommGroup W] [Module K W]

/-- Over a field $K$, the canonical inclusion map `TensorProduct.mapIncl X Y` restricts to a
$K$-linear equivalence from $X \otimes_K Y$ onto its range in $V \otimes_K W$. -/
noncomputable def Submodule.rangeMapInclEquiv (X : Submodule K V) (Y : Submodule K W) :
    (↥X ⊗[K] ↥Y) ≃ₗ[K] ↥(LinearMap.range (TensorProduct.mapIncl X Y)) :=
  LinearEquiv.ofInjective (TensorProduct.mapIncl X Y)
    (Module.Flat.tensorProduct_mapIncl_injective_of_right X Y)

/-- Definitional unfolding of `Submodule.rangeMapInclEquiv` via `LinearEquiv.ofInjective`. -/
theorem Submodule.rangeMapInclEquiv_def (X : Submodule K V) (Y : Submodule K W) :
    X.rangeMapInclEquiv Y =
      LinearEquiv.ofInjective (TensorProduct.mapIncl X Y)
        (Module.Flat.tensorProduct_mapIncl_injective_of_right X Y) := by
  rfl

/-- Coercing `X.rangeMapInclEquiv Y z` to `V ⊗[K] W` gives `TensorProduct.mapIncl X Y z`. -/
@[simp, grind =]
theorem Submodule.coe_rangeMapInclEquiv_apply (X : Submodule K V) (Y : Submodule K W)
    (z : ↥X ⊗[K] ↥Y) :
    (X.rangeMapInclEquiv Y z : V ⊗[K] W) = TensorProduct.mapIncl X Y z := by
  rfl

/-- Coercing `X.rangeMapInclEquiv Y (x ⊗ₜ y)` to `V ⊗[K] W` gives `(x : V) ⊗ₜ (y : W)`. -/
@[grind =]
theorem Submodule.coe_rangeMapInclEquiv_tmul (X : Submodule K V) (Y : Submodule K W)
    (x : ↥X) (y : ↥Y) :
    (X.rangeMapInclEquiv Y (x ⊗ₜ[K] y) : V ⊗[K] W) = (x : V) ⊗ₜ[K] (y : W) := by
  rfl

/-- Inverse of `Submodule.rangeMapInclEquiv` on `TensorProduct.mapIncl X Y z` recovers `z`. -/
@[simp, grind =]
theorem Submodule.rangeMapInclEquiv_symm_mapIncl (X : Submodule K V) (Y : Submodule K W)
    (z : ↥X ⊗[K] ↥Y) :
    (X.rangeMapInclEquiv Y).symm
        ⟨TensorProduct.mapIncl X Y z, LinearMap.mem_range_self _ z⟩ = z :=
  (X.rangeMapInclEquiv Y).symm_apply_apply z

/-- Universe-polymorphic cardinal dimension of the subspace tensor product
`LinearMap.range (TensorProduct.mapIncl X Y)` over a field $K$. -/
theorem Submodule.rank_range_mapIncl_lift (X : Submodule K V) (Y : Submodule K W) :
    Module.rank K ↥(LinearMap.range (TensorProduct.mapIncl X Y)) =
      Cardinal.lift.{w} (Module.rank K ↥X) * Cardinal.lift.{v} (Module.rank K ↥Y) := by
  rw [← (X.rangeMapInclEquiv Y).rank_eq, _root_.rank_tensorProduct]

/-- Cardinal dimension of `LinearMap.range (TensorProduct.mapIncl X Y)` over a field $K$ when the
ambient spaces $V$ and $W$ share a universe. -/
theorem Submodule.rank_range_mapIncl {V₂ : Type v} [AddCommGroup V₂] [Module K V₂]
    (X : Submodule K V) (Y : Submodule K V₂) :
    Module.rank K ↥(LinearMap.range (TensorProduct.mapIncl X Y)) =
      Module.rank K ↥X * Module.rank K ↥Y := by
  simpa using Submodule.rank_range_mapIncl_lift X Y

/-- Finite dimension `Module.finrank` of `LinearMap.range (TensorProduct.mapIncl X Y)` over a field
$K$ (both sides evaluate to $0$ when either factor is infinite-dimensional and the other is
nonzero, or when either factor is trivial). -/
theorem Submodule.finrank_range_mapIncl (X : Submodule K V) (Y : Submodule K W) :
    Module.finrank K ↥(LinearMap.range (TensorProduct.mapIncl X Y)) =
      Module.finrank K ↥X * Module.finrank K ↥Y := by
  rw [← (X.rangeMapInclEquiv Y).finrank_eq, Module.finrank_tensorProduct]

/-- Over a field $K$, if subspaces $X, A_1, A_2 \le V$ and $Y, B_1, B_2 \le W$ satisfy
$X \sqcap A_1 = \bot$ and $Y \sqcap B_2 = \bot$, then the subspace tensor product of $X$ and $Y$
intersects the sum of those of $(A_1, B_1)$ and $(A_2, B_2)$ trivially in $V \otimes_K W$. -/
theorem Submodule.range_mapIncl_inf_sup_range_mapIncl_eq_bot
    {A₁ A₂ X : Submodule K V} {B₁ B₂ Y : Submodule K W}
    (hXA₁ : X ⊓ A₁ = ⊥) (hYB₂ : Y ⊓ B₂ = ⊥) :
    LinearMap.range (TensorProduct.mapIncl X Y) ⊓
      (LinearMap.range (TensorProduct.mapIncl A₁ B₁) ⊔
        LinearMap.range (TensorProduct.mapIncl A₂ B₂)) = ⊥ := by
  obtain ⟨πX, hπX_id, hπX_zero⟩ := Submodule.exists_linearMap_id_on_of_inf_eq_bot hXA₁
  obtain ⟨πY, hπY_id, hπY_zero⟩ := Submodule.exists_linearMap_id_on_of_inf_eq_bot hYB₂
  rw [eq_bot_iff]
  rintro z ⟨hzXY, hzAB⟩
  rw [Submodule.mem_bot]
  have hXY : LinearMap.range (TensorProduct.mapIncl X Y) ≤
      LinearMap.ker (TensorProduct.map πX πY - LinearMap.id) := by
    rw [TensorProduct.range_mapIncl, Submodule.map₂_le]
    intro x hx y hy
    simp [LinearMap.mem_ker, hπX_id x hx, hπY_id y hy]
  have hAB : LinearMap.range (TensorProduct.mapIncl A₁ B₁) ⊔
      LinearMap.range (TensorProduct.mapIncl A₂ B₂) ≤
      LinearMap.ker (TensorProduct.map πX πY) := by
    refine sup_le ?_ ?_
    · rw [TensorProduct.range_mapIncl, Submodule.map₂_le]
      intro a ha _ _
      simp [LinearMap.mem_ker, hπX_zero a ha]
    · rw [TensorProduct.range_mapIncl, Submodule.map₂_le]
      intro _ _ b hb
      simp [LinearMap.mem_ker, hπY_zero b hb]
  have hz_self : TensorProduct.map πX πY z = z := sub_eq_zero.mp (hXY hzXY)
  rw [← hz_self]
  exact hAB hzAB

private theorem mem_range_mapIncl_iff_dual_aux {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (P : Submodule K M) (Q : Submodule K N) (z : M ⊗[K] N) :
    z ∈ LinearMap.range (TensorProduct.mapIncl P Q) ↔
      (∀ g : M →ₗ[K] K, LinearMap.tensorComponent g (TensorProduct.comm K M N z) ∈ Q) ∧
        (∀ f : N →ₗ[K] K, LinearMap.tensorComponent f z ∈ P) := by
  have hPQ : Function.Injective (Q.subtype.lTensor (M ⧸ P)) :=
    Module.Flat.lTensor_preserves_injective_linearMap Q.subtype Q.subtype_injective
  have hswap : (TensorProduct.comm K M N).toLinearMap ∘ₗ Q.subtype.lTensor M =
      Q.subtype.rTensor M ∘ₗ (TensorProduct.comm K M ↥Q).toLinearMap := by
    ext m q
    rfl
  have hcomm : z ∈ LinearMap.range (Q.subtype.lTensor M) ↔
      TensorProduct.comm K M N z ∈ LinearMap.range (Q.subtype.rTensor M) := by
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨TensorProduct.comm K M ↥Q w, (DFunLike.congr_fun hswap w).symm⟩
    · rintro ⟨w, hw⟩
      refine ⟨(TensorProduct.comm K M ↥Q).symm w, ?_⟩
      apply (TensorProduct.comm K M N).injective
      have h1 := DFunLike.congr_fun hswap ((TensorProduct.comm K M ↥Q).symm w)
      simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
        LinearEquiv.apply_symm_apply] at h1
      exact h1.trans hw
  change z ∈ LinearMap.range (TensorProduct.map P.subtype Q.subtype) ↔ _
  rw [Submodule.range_map_subtype_subtype P Q hPQ, Submodule.mem_inf, hcomm,
    LinearMap.rTensor_def, LinearMap.rTensor_def,
    Submodule.tensor_mem_range_iff_forall_tensorComponent_mem,
    Submodule.tensor_mem_range_iff_forall_tensorComponent_mem]

private theorem iInf_range_mapIncl_aux {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {ι : Sort*} (P : ι → Submodule K M) (Q : ι → Submodule K N) :
    LinearMap.range (TensorProduct.mapIncl (⨅ i, P i) (⨅ i, Q i)) =
      ⨅ i, LinearMap.range (TensorProduct.mapIncl (P i) (Q i)) := by
  ext z
  simp only [Submodule.mem_iInf, mem_range_mapIncl_iff_dual_aux]
  exact ⟨fun h i ↦ ⟨fun g ↦ h.1 g i, fun f ↦ h.2 f i⟩,
    fun h ↦ ⟨fun g i ↦ (h i).1 g, fun f i ↦ (h i).2 f⟩⟩

/-- Over a field $K$, `TensorProduct.mapIncl` commutes with binary intersections of subspaces:
$(A \sqcap B) \otimes_K (C \sqcap D) = (A \otimes_K C) \sqcap (B \otimes_K D)$ inside
$V \otimes_K W$. -/
theorem Submodule.range_mapIncl_inf (A B : Submodule K V) (C D : Submodule K W) :
    LinearMap.range (TensorProduct.mapIncl (A ⊓ B) (C ⊓ D)) =
      LinearMap.range (TensorProduct.mapIncl A C) ⊓
        LinearMap.range (TensorProduct.mapIncl B D) := by
  let famL : Bool → Submodule K V := fun b ↦ cond b A B
  let famR : Bool → Submodule K W := fun b ↦ cond b C D
  have hL : A ⊓ B = ⨅ b, famL b := by rw [iInf_bool_eq]; rfl
  have hR : C ⊓ D = ⨅ b, famR b := by rw [iInf_bool_eq]; rfl
  rw [hL, hR, iInf_range_mapIncl_aux, iInf_bool_eq]
  rfl

end TwoFactorField

/-! ### Canonical submodule tensor powers in `⨂[R]^n V` -/

section SubmoduleTensorPowerSemiring

variable {R V V₂ : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid V₂] [Module R V₂]

/-- The $n$-fold tensor power submodule $W^{\otimes n} \le \bigotimes_R^n V$ of a submodule
$W \le V$ over a commutative semiring $R$, defined as the range of
`PiTensorProduct.map (fun _ : Fin n ↦ W.subtype)`. -/
@[expose]
def Submodule.tensorPower (W : Submodule R V) (n : ℕ) : Submodule R (⨂[R]^n V) :=
  LinearMap.range (PiTensorProduct.map fun _ : Fin n ↦ W.subtype)

/-- Definitional unfolding of `Submodule.tensorPower` as the range of `PiTensorProduct.map`. -/
theorem Submodule.tensorPower_def (W : Submodule R V) (n : ℕ) :
    W.tensorPower n = LinearMap.range (PiTensorProduct.map fun _ : Fin n ↦ W.subtype) :=
  rfl

/-- Every image of `PiTensorProduct.map (fun _ ↦ W.subtype)` belongs to `W.tensorPower n`. -/
@[simp, grind ←]
theorem Submodule.map_subtype_mem_tensorPower (W : Submodule R V) (n : ℕ) (x : ⨂[R]^n ↥W) :
    PiTensorProduct.map (fun _ : Fin n ↦ W.subtype) x ∈ W.tensorPower n :=
  LinearMap.mem_range_self _ x

/-- A pure tensor `PiTensorProduct.tprod R f` with factors in $W$ belongs to `W.tensorPower n`. -/
theorem Submodule.tprod_mem_tensorPower {W : Submodule R V} {n : ℕ} {f : Fin n → V}
    (hf : ∀ i, f i ∈ W) : PiTensorProduct.tprod R f ∈ W.tensorPower n :=
  ⟨PiTensorProduct.tprod R fun i ↦ ⟨f i, hf i⟩, PiTensorProduct.map_tprod _ _⟩

/-- `Submodule.tensorPower W n` equals the $R$-submodule spanned by pure tensors whose entries all
belong to $W$. -/
theorem Submodule.tensorPower_eq_span (W : Submodule R V) (n : ℕ) :
    W.tensorPower n =
      Submodule.span R {t | ∃ f : Fin n → V, (∀ i, f i ∈ W) ∧ PiTensorProduct.tprod R f = t} := by
  rw [Submodule.tensorPower_def, PiTensorProduct.map_range_eq_span_tprod]
  congr 1
  ext t
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨fun i ↦ (m i : V), fun i ↦ (m i).property, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun i ↦ ⟨f i, hf i⟩, rfl⟩

/-- Inclusion out of `W.tensorPower n` reduces to checking pure tensors with factors in $W$. -/
theorem Submodule.tensorPower_le_iff {W : Submodule R V} {n : ℕ}
    {P : Submodule R (⨂[R]^n V)} :
    W.tensorPower n ≤ P ↔ ∀ f : Fin n → V, (∀ i, f i ∈ W) → PiTensorProduct.tprod R f ∈ P := by
  rw [Submodule.tensorPower_eq_span, Submodule.span_le]
  constructor
  · intro h f hf
    exact h ⟨f, hf, rfl⟩
  · rintro h _ ⟨f, hf, rfl⟩
    exact h f hf

/-- Monotonicity of `Submodule.tensorPower` with respect to submodule inclusion. -/
theorem Submodule.tensorPower_mono {W₁ W₂ : Submodule R V} (h : W₁ ≤ W₂) (n : ℕ) :
    W₁.tensorPower n ≤ W₂.tensorPower n := by
  rw [Submodule.tensorPower_le_iff]
  exact fun f hf ↦ Submodule.tprod_mem_tensorPower fun i ↦ h (hf i)

/-- In degree $0$, `W.tensorPower 0` is the whole ambient scalar module `⨂[R]^0 V` for every
submodule $W \le V$. -/
@[simp, grind =]
theorem Submodule.tensorPower_zero (W : Submodule R V) : W.tensorPower 0 = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r f => exact Submodule.smul_mem _ r (Submodule.tprod_mem_tensorPower fun i ↦ i.elim0)
  | add x y hx hy => exact Submodule.add_mem _ hx hy

/-- The $n$-fold tensor power of the top submodule $\top \le V$ is $\top \le \bigotimes_R^n V$. -/
@[simp, grind =]
theorem Submodule.tensorPower_top (n : ℕ) : (⊤ : Submodule R V).tensorPower n = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r f =>
      exact Submodule.smul_mem _ r (Submodule.tprod_mem_tensorPower fun _ ↦ Submodule.mem_top)
  | add x y hx hy => exact Submodule.add_mem _ hx hy

/-- For any positive exponent $n > 0$, the $n$-fold tensor power of the zero submodule
$\bot \le V$ is $\bot \le \bigotimes_R^n V$. -/
@[simp, grind =]
theorem Submodule.tensorPower_bot_of_pos {n : ℕ} (hn : 0 < n) :
    (⊥ : Submodule R V).tensorPower n = ⊥ := by
  rw [eq_bot_iff, Submodule.tensorPower_le_iff]
  intro f hf
  rw [Submodule.mem_bot]
  exact (PiTensorProduct.tprod R).map_coord_zero ⟨0, hn⟩ ((Submodule.mem_bot R).mp (hf ⟨0, hn⟩))

/-- Pushing `W.tensorPower n` forward along the diagonal tensor-power map of $f : V \to_R V_2$
yields `(W.map f).tensorPower n`. -/
theorem Submodule.map_tensorPower (f : V →ₗ[R] V₂) (W : Submodule R V) (n : ℕ) :
    (W.tensorPower n).map (PiTensorProduct.map fun _ : Fin n ↦ f) = (W.map f).tensorPower n := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.tensorPower_le_iff]
    intro g hg
    rw [Submodule.mem_comap, PiTensorProduct.map_tprod]
    exact Submodule.tprod_mem_tensorPower fun i ↦ Submodule.mem_map_of_mem (hg i)
  · rw [Submodule.tensorPower_le_iff]
    intro h hh
    choose g hgW hfg using fun i ↦ hh i
    refine ⟨PiTensorProduct.tprod R g, Submodule.tprod_mem_tensorPower hgW, ?_⟩
    rw [PiTensorProduct.map_tprod]
    exact congrArg (PiTensorProduct.tprod R) (funext hfg)

/-- Reindexing along `TensorPower.cast R V h` maps `W.tensorPower a` onto `W.tensorPower b`. -/
theorem Submodule.map_cast_tensorPower (W : Submodule R V) {a b : ℕ} (h : a = b) :
    (W.tensorPower a).map (TensorPower.cast R V h).toLinearMap = W.tensorPower b := by
  subst h
  simp

/-- Under `TauCeti.TensorPower.oneEquiv R V`, `W.tensorPower 1` maps onto $W$. -/
theorem Submodule.map_oneEquiv_tensorPower (W : Submodule R V) :
    (W.tensorPower 1).map (TauCeti.TensorPower.oneEquiv R V).toLinearMap = W := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.tensorPower_le_iff]
    intro f hf
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, TauCeti.TensorPower.oneEquiv_tprod]
    exact hf 0
  · intro x hx
    refine ⟨(TauCeti.TensorPower.oneEquiv R V).symm x, ?_,
      (TauCeti.TensorPower.oneEquiv R V).apply_symm_apply x⟩
    rw [TauCeti.TensorPower.oneEquiv_symm_apply]
    exact Submodule.tprod_mem_tensorPower fun _ ↦ hx

/-- Concatenation along `TensorPower.mulEquiv` carries the two-factor subspace tensor product of
`W.tensorPower a` and `W.tensorPower b` onto `W.tensorPower (a + b)`. -/
theorem Submodule.map_mulEquiv_range_mapIncl_tensorPower (W : Submodule R V) (a b : ℕ) :
    (LinearMap.range (TensorProduct.mapIncl (W.tensorPower a) (W.tensorPower b))).map
        (TensorPower.mulEquiv (R := R) (M := V) (n := a) (m := b)).toLinearMap =
      W.tensorPower (a + b) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, TensorProduct.range_mapIncl, Submodule.map₂_le]
    intro x hx y hy
    rcases hx with ⟨u, rfl⟩
    rcases hy with ⟨v, rfl⟩
    rw [Submodule.mem_comap, TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap]
    have hcomm := DFunLike.congr_fun
      (TauCeti.TensorPower.mulEquiv_comp_map_const (R := R) a b W.subtype) (u ⊗ₜ[R] v)
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      TensorProduct.map_tmul] at hcomm
    rw [hcomm]
    exact W.map_subtype_mem_tensorPower (a + b) _
  · rw [Submodule.tensorPower_le_iff]
    intro f hf
    let u : ⨂[R]^a V := PiTensorProduct.tprod R (fun i : Fin a ↦ f (Fin.castAdd b i))
    let v : ⨂[R]^b V := PiTensorProduct.tprod R (fun j : Fin b ↦ f (Fin.natAdd a j))
    have hu : u ∈ W.tensorPower a := Submodule.tprod_mem_tensorPower fun i ↦ hf (Fin.castAdd b i)
    have hv : v ∈ W.tensorPower b := Submodule.tprod_mem_tensorPower fun j ↦ hf (Fin.natAdd a j)
    refine ⟨u ⊗ₜ[R] v, ?_, ?_⟩
    · rw [TensorProduct.range_mapIncl]
      exact Submodule.apply_mem_map₂ (TensorProduct.mk R _ _) hu hv
    · rw [LinearEquiv.coe_toLinearMap, ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod,
        Fin.append_castAdd_natAdd]

/-- Splitting along `TensorPower.mulEquiv.symm` carries `W.tensorPower (a + b)` onto
`LinearMap.range (TensorProduct.mapIncl (W.tensorPower a) (W.tensorPower b))`. -/
theorem Submodule.map_mulEquiv_symm_tensorPower (W : Submodule R V) (a b : ℕ) :
    (W.tensorPower (a + b)).map
        (TensorPower.mulEquiv (R := R) (M := V) (n := a) (m := b)).symm.toLinearMap =
      LinearMap.range (TensorProduct.mapIncl (W.tensorPower a) (W.tensorPower b)) := by
  rw [← W.map_mulEquiv_range_mapIncl_tensorPower a b, ← Submodule.map_comp,
    LinearEquiv.symm_comp, Submodule.map_id]

/-- If a submodule $W \le V$ is finitely generated over a commutative semiring $R$, then its
$n$-fold tensor power submodule `W.tensorPower n` is finitely generated over $R$. -/
theorem Submodule.finite_tensorPower (W : Submodule R V) (n : ℕ) [Module.Finite R ↥W] :
    Module.Finite R ↥(W.tensorPower n) :=
  Module.Finite.range (PiTensorProduct.map fun _ : Fin n ↦ W.subtype)

namespace Submodule

/-- Finite-generation instance for `W.tensorPower n` when $W \le V$ is finitely generated over a
commutative semiring $R$. -/
instance instFiniteTensorPower (W : Submodule R V) (n : ℕ) [Module.Finite R ↥W] :
    Module.Finite R ↥(W.tensorPower n) :=
  W.finite_tensorPower n

end Submodule

end SubmoduleTensorPowerSemiring

/-! ### Injectivity, subspace tensor-power equivalence, and dimension over fields -/

section SubmoduleTensorPowerField

universe u v

variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]

/-- Over a field $K$, `PiTensorProduct.map f` is injective for any indexed family of injective
$K$-linear maps `f i : s i →ₗ[K] t i`. -/
theorem PiTensorProduct.map_injective_of_injective {ι : Type*} {s t : ι → Type*}
    [∀ i, AddCommGroup (s i)] [∀ i, Module K (s i)]
    [∀ i, AddCommGroup (t i)] [∀ i, Module K (t i)]
    {f : ∀ i, s i →ₗ[K] t i} (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (PiTensorProduct.map f) := by
  choose g hg using fun i ↦
    (f i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hf i))
  have hcomp : PiTensorProduct.map g ∘ₗ PiTensorProduct.map f = LinearMap.id := by
    rw [← PiTensorProduct.map_comp, funext hg, PiTensorProduct.map_id]
  exact Function.LeftInverse.injective fun x ↦ DFunLike.congr_fun hcomp x

/-- Over a field $K$, the canonical map `PiTensorProduct.map (fun _ : Fin n ↦ W.subtype)` from
`⨂[K]^n ↥W` into `⨂[K]^n V` is injective. -/
theorem Submodule.map_subtype_tensorPower_injective (W : Submodule K V) (n : ℕ) :
    Function.Injective (PiTensorProduct.map fun _ : Fin n ↦ W.subtype) :=
  PiTensorProduct.map_injective_of_injective fun _ ↦ W.subtype_injective

/-- Over a field $K$, `PiTensorProduct.map (fun _ : Fin n ↦ W.subtype)` restricts to a $K$-linear
equivalence between `⨂[K]^n ↥W` and `↥(W.tensorPower n)`. -/
noncomputable def Submodule.tensorPowerEquiv (W : Submodule K V) (n : ℕ) :
    (⨂[K]^n ↥W) ≃ₗ[K] ↥(W.tensorPower n) :=
  LinearEquiv.ofInjective (PiTensorProduct.map fun _ : Fin n ↦ W.subtype)
    (W.map_subtype_tensorPower_injective n)

/-- Definitional unfolding of `Submodule.tensorPowerEquiv` via `LinearEquiv.ofInjective`. -/
theorem Submodule.tensorPowerEquiv_def (W : Submodule K V) (n : ℕ) :
    W.tensorPowerEquiv n =
      LinearEquiv.ofInjective (PiTensorProduct.map fun _ : Fin n ↦ W.subtype)
        (W.map_subtype_tensorPower_injective n) := by
  rfl

/-- Coercing `W.tensorPowerEquiv n x` to `⨂[K]^n V` applies `PiTensorProduct.map`. -/
@[simp, grind =]
theorem Submodule.coe_tensorPowerEquiv_apply (W : Submodule K V) (n : ℕ) (x : ⨂[K]^n ↥W) :
    (W.tensorPowerEquiv n x : ⨂[K]^n V) = PiTensorProduct.map (fun _ : Fin n ↦ W.subtype) x := by
  rfl

/-- Coercing `W.tensorPowerEquiv n` on a pure tensor `tprod K f` embeds each factor in `V`. -/
@[grind =]
theorem Submodule.coe_tensorPowerEquiv_tprod (W : Submodule K V) (n : ℕ) (f : Fin n → ↥W) :
    (W.tensorPowerEquiv n (PiTensorProduct.tprod K f) : ⨂[K]^n V) =
      PiTensorProduct.tprod K fun i ↦ (f i : V) := by
  exact PiTensorProduct.map_tprod _ f

/-- Inverse of `Submodule.tensorPowerEquiv` on `PiTensorProduct.map (fun _ ↦ W.subtype) x`. -/
@[simp, grind =]
theorem Submodule.tensorPowerEquiv_symm_map_subtype (W : Submodule K V) (n : ℕ) (x : ⨂[K]^n ↥W) :
    (W.tensorPowerEquiv n).symm
        ⟨PiTensorProduct.map (fun _ : Fin n ↦ W.subtype) x, W.map_subtype_mem_tensorPower n x⟩ =
      x :=
  (W.tensorPowerEquiv n).symm_apply_apply x

/-- Inverse of `Submodule.tensorPowerEquiv` on `tprod K f` with factors in `W`. -/
@[simp, grind =]
theorem Submodule.tensorPowerEquiv_symm_tprod (W : Submodule K V) (n : ℕ) (f : Fin n → V)
    (hf : ∀ i, f i ∈ W) :
    (W.tensorPowerEquiv n).symm ⟨PiTensorProduct.tprod K f, Submodule.tprod_mem_tensorPower hf⟩ =
      PiTensorProduct.tprod K fun i ↦ ⟨f i, hf i⟩ :=
  (W.tensorPowerEquiv n).injective <| Subtype.ext <| by simp

private noncomputable def splitLastEquiv (R : Type*) [CommSemiring R] (M : Type*)
    [AddCommMonoid M] [Module R M] (s : ℕ) :
    ⨂[R]^(s + 1) M ≃ₗ[R] ⨂[R]^s M ⊗[R] M :=
  (TensorPower.mulEquiv (R := R) (M := M) (n := s) (m := 1)).symm.trans
    (LinearEquiv.lTensor (⨂[R]^s M) (TauCeti.TensorPower.oneEquiv R M))

private theorem map_splitLastEquiv_tensorPower {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (W : Submodule R M) (s : ℕ) :
    (W.tensorPower (s + 1)).map (splitLastEquiv R M s).toLinearMap =
      LinearMap.range (TensorProduct.mapIncl (W.tensorPower s) W) := by
  have hlTensor : (LinearMap.range (TensorProduct.mapIncl (W.tensorPower s) (W.tensorPower 1))).map
      (LinearEquiv.lTensor (⨂[R]^s M) (TauCeti.TensorPower.oneEquiv R M)).toLinearMap =
      LinearMap.range (TensorProduct.mapIncl (W.tensorPower s) W) := by
    rw [TensorProduct.range_mapIncl, TensorProduct.range_mapIncl]
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, Submodule.map₂_le]
      intro x hx y hy
      exact Submodule.apply_mem_map₂ (TensorProduct.mk R _ _) hx
        (W.map_oneEquiv_tensorPower ▸ Submodule.mem_map_of_mem hy)
    · rw [Submodule.map₂_le]
      intro x hx w hw
      obtain ⟨y, hy, rfl⟩ := W.map_oneEquiv_tensorPower.symm ▸ hw
      exact ⟨x ⊗ₜ[R] y, Submodule.apply_mem_map₂ (TensorProduct.mk R _ _) hx hy, rfl⟩
  have htrans : (splitLastEquiv R M s).toLinearMap =
      (LinearEquiv.lTensor (⨂[R]^s M) (TauCeti.TensorPower.oneEquiv R M)).toLinearMap ∘ₗ
        (TensorPower.mulEquiv (R := R) (M := M) (n := s) (m := 1)).symm.toLinearMap :=
    rfl
  rw [htrans, Submodule.map_comp, W.map_mulEquiv_symm_tensorPower s 1, hlTensor]

/-- Universe-polymorphic cardinal dimension of the $n$-th tensor power `⨂[K]^n V` over a field
$K$. -/
theorem TensorPower.rank_eq_lift (n : ℕ) :
    Module.rank K (⨂[K]^n V) = Cardinal.lift.{u} (Module.rank K V) ^ n := by
  induction n with
  | zero =>
      rw [pow_zero]
      have h := (TensorPower.algebraMap₀ : K ≃ₗ[K] ⨂[K]^0 V).symm.lift_rank_eq
      rw [Module.rank_self, Cardinal.lift_one] at h
      exact Cardinal.lift_eq_one.mp h
  | succ n ih =>
      rw [(splitLastEquiv K V n).rank_eq, _root_.rank_tensorProduct, ih, pow_succ]
      have h1 : Cardinal.lift.{v, max u v} (Cardinal.lift.{u, v} (Module.rank K V) ^ n) =
          Cardinal.lift.{u, v} (Module.rank K V) ^ n := by
        simpa [max_comm] using
          Cardinal.lift_id'.{v, u} (Cardinal.lift.{u, v} (Module.rank K V) ^ n)
      have h2 : Cardinal.lift.{max u v, v} (Module.rank K V) =
          Cardinal.lift.{u, v} (Module.rank K V) := by
        simpa [max_comm] using congrFun Cardinal.lift_umax.{v, u} (Module.rank K V)
      rw [h1, h2]

/-- Cardinal dimension of `⨂[K]^n E` over a field $K$ when $E$ and $K$ share a universe. -/
theorem TensorPower.rank_eq {E : Type u} [AddCommGroup E] [Module K E] (n : ℕ) :
    Module.rank K (⨂[K]^n E) = Module.rank K E ^ n := by
  simpa using TensorPower.rank_eq_lift (K := K) (V := E) n

/-- Finite dimension `Module.finrank` of `⨂[K]^n V` over a field $K$ (both sides evaluate to $0$
when $V$ is infinite-dimensional and $n \ge 1$, and to $1$ when $n = 0$). -/
theorem TensorPower.finrank_eq (n : ℕ) :
    Module.finrank K (⨂[K]^n V) = Module.finrank K V ^ n := by
  induction n with
  | zero =>
      rw [pow_zero, ← (TensorPower.algebraMap₀ : K ≃ₗ[K] ⨂[K]^0 V).finrank_eq, Module.finrank_self]
  | succ n ih =>
      rw [(splitLastEquiv K V n).finrank_eq, Module.finrank_tensorProduct, ih, pow_succ]

/-- Universe-polymorphic cardinal dimension of the subspace tensor power `W.tensorPower n` over a
field $K$. -/
theorem Submodule.rank_tensorPower_lift (W : Submodule K V) (n : ℕ) :
    Module.rank K ↥(W.tensorPower n) = Cardinal.lift.{u} (Module.rank K ↥W) ^ n := by
  rw [← (W.tensorPowerEquiv n).rank_eq, TensorPower.rank_eq_lift]

/-- Cardinal dimension of `W.tensorPower n` over a field $K$ when $E$ and $K$ share a universe. -/
theorem Submodule.rank_tensorPower {E : Type u} [AddCommGroup E] [Module K E]
    (W : Submodule K E) (n : ℕ) :
    Module.rank K ↥(W.tensorPower n) = Module.rank K ↥W ^ n := by
  simpa using Submodule.rank_tensorPower_lift W n

/-- Finite dimension `Module.finrank` of `W.tensorPower n` over a field $K$ (both sides evaluate
to $0$ when $W$ is infinite-dimensional and $n \ge 1$, and to $1$ when $n = 0$). -/
theorem Submodule.finrank_tensorPower (W : Submodule K V) (n : ℕ) :
    Module.finrank K ↥(W.tensorPower n) = Module.finrank K ↥W ^ n := by
  rw [← (W.tensorPowerEquiv n).finrank_eq, TensorPower.finrank_eq]

end SubmoduleTensorPowerField

/-! ### Intersections, finite-sum disjointness, and sum-inclusion dichotomy over fields -/

section SubspacePowerIntersections

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem map_linearEquiv_iInf {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) {ι : Sort*} (P : ι → Submodule K M) :
    (⨅ i, P i).map e.toLinearMap = ⨅ i, (P i).map e.toLinearMap := by
  ext y
  simp only [Submodule.mem_map_equiv, Submodule.mem_iInf]

/-- Over a field $K$, taking the $n$-fold subspace tensor power commutes with arbitrary indexed
intersections (including empty index sorts, where both sides equal $\top$). -/
theorem Submodule.tensorPower_iInf {ι : Sort*} (X : ι → Submodule K V) (n : ℕ) :
    (⨅ i, X i).tensorPower n = ⨅ i, (X i).tensorPower n := by
  induction n with
  | zero => simp
  | succ s ih =>
      refine Submodule.map_injective_of_injective (splitLastEquiv K V s).injective ?_
      rw [map_splitLastEquiv_tensorPower, ih, iInf_range_mapIncl_aux, map_linearEquiv_iInf]
      exact iInf_congr fun i ↦ (map_splitLastEquiv_tensorPower (X i) s).symm

/-- Over a field $K$, taking the $n$-fold subspace tensor power commutes with binary intersections:
$(X \sqcap Y)^{\otimes n} = X^{\otimes n} \sqcap Y^{\otimes n}$. -/
theorem Submodule.tensorPower_inf (X Y : Submodule K V) (n : ℕ) :
    (X ⊓ Y).tensorPower n = X.tensorPower n ⊓ Y.tensorPower n := by
  let fam : Bool → Submodule K V := fun b ↦ cond b X Y
  have hXY : X ⊓ Y = ⨅ b, fam b := by rw [iInf_bool_eq]; rfl
  rw [hXY, Submodule.tensorPower_iInf, iInf_bool_eq]
  rfl

/-- Over a field $K$, taking the $n$-fold subspace tensor power commutes with finite intersections
over any `s : Finset ι` (including $s = \emptyset$, where both sides equal $\top$). -/
theorem Submodule.tensorPower_biInf {ι : Type*} (s : Finset ι) (X : ι → Submodule K V) (n : ℕ) :
    (⨅ i ∈ s, X i).tensorPower n = ⨅ i ∈ s, (X i).tensorPower n := by
  simp only [Submodule.tensorPower_iInf]

/-- Finite-sum disjointness of subspace tensor powers over a field $K$: if $S$ is a finite index
set, $W \sqcap U_i = \bot$ for every $i \in S$, and $|S| \le s$, then
$W^{\otimes s} \sqcap \bigsqcup_{i \in S} U_i^{\otimes s} = \bot$ inside $\bigotimes_K^s V$. -/
theorem Submodule.tensorPower_inf_biSup_tensorPower_eq_bot {ι : Type*} (S : Finset ι)
    (U : ι → Submodule K V) (W : Submodule K V) (hWU : ∀ i ∈ S, W ⊓ U i = ⊥)
    {s : ℕ} (hs : S.card ≤ s) :
    W.tensorPower s ⊓ (⨆ i ∈ S, (U i).tensorPower s) = ⊥ := by
  classical
  induction S using Finset.induction generalizing s with
  | empty => simp
  | @insert a S ha ih =>
      rw [Finset.card_insert_of_notMem ha] at hs
      obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      have ht : S.card ≤ t := by omega
      have ih_t : W.tensorPower t ⊓ (⨆ i ∈ S, (U i).tensorPower t) = ⊥ :=
        ih (fun i hi ↦ hWU i (Finset.mem_insert_of_mem hi)) ht
      have ha_disj : W ⊓ U a = ⊥ := hWU a (Finset.mem_insert_self a S)
      have h_two := Submodule.range_mapIncl_inf_sup_range_mapIncl_eq_bot
        (X := W.tensorPower t) (Y := W)
        (A₁ := ⨆ i ∈ S, (U i).tensorPower t) (B₁ := (⊤ : Submodule K V))
        (A₂ := (U a).tensorPower t) (B₂ := U a) ih_t ha_disj
      refine Submodule.map_injective_of_injective (splitLastEquiv K V t).injective ?_
      rw [Submodule.map_bot, Submodule.map_inf _ (splitLastEquiv K V t).injective,
        map_splitLastEquiv_tensorPower, eq_bot_iff, ← h_two]
      refine inf_le_inf_left _ ?_
      rw [Finset.iSup_insert, Submodule.map_sup, sup_comm]
      refine sup_le_sup ?_ (map_splitLastEquiv_tensorPower (U a) t).le
      rw [Submodule.map_iSup]
      refine iSup_le fun i ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun hi ↦ ?_
      rw [map_splitLastEquiv_tensorPower]
      exact Submodule.range_mapIncl_mono (le_biSup (fun j ↦ (U j).tensorPower t) hi) le_top

/-- Binary disjointness of positive subspace tensor powers over a field $K$: if $W \sqcap U = \bot$
and $1 \le s$, then $W^{\otimes s} \sqcap U^{\otimes s} = \bot$. -/
theorem Submodule.tensorPower_inf_tensorPower_eq_bot {W U : Submodule K V}
    (hWU : W ⊓ U = ⊥) {s : ℕ} (hs : 1 ≤ s) :
    W.tensorPower s ⊓ U.tensorPower s = ⊥ := by
  simpa using Submodule.tensorPower_inf_biSup_tensorPower_eq_bot ({()} : Finset Unit)
    (fun _ ↦ U) W (fun _ _ ↦ hWU) (by simpa using hs)

/-- `Fintype`-indexed finite-sum disjointness of subspace tensor powers over a field $K$. -/
theorem Submodule.tensorPower_inf_iSup_tensorPower_eq_bot_of_fintype {ι : Type*} [Fintype ι]
    (U : ι → Submodule K V) (W : Submodule K V) (hWU : ∀ i : ι, W ⊓ U i = ⊥)
    {s : ℕ} (hs : Fintype.card ι ≤ s) :
    W.tensorPower s ⊓ (⨆ i : ι, (U i).tensorPower s) = ⊥ := by
  simpa using Submodule.tensorPower_inf_biSup_tensorPower_eq_bot (Finset.univ : Finset ι)
    U W (fun i _ ↦ hWU i) (by simpa using hs)

private noncomputable def contractLast (φ : Module.Dual K V) (m : ℕ) :
    ⨂[K]^(m + 1) V →ₗ[K] ⨂[K]^m V :=
  LinearMap.tensorComponent φ ∘ₗ (splitLastEquiv K V m).toLinearMap

private theorem contractLast_symm_tmul (φ : Module.Dual K V) (m : ℕ) (z : ⨂[K]^m V) (w : V) :
    contractLast φ m ((splitLastEquiv K V m).symm (z ⊗ₜ[K] w)) = φ w • z := by
  simp [contractLast]

private theorem splitLastEquiv_symm_tmul_mem_tensorPower {X : Submodule K V} {m : ℕ}
    {z : ⨂[K]^m V} (hz : z ∈ X.tensorPower m) {w : V} (hw : w ∈ X) :
    (splitLastEquiv K V m).symm (z ⊗ₜ[K] w) ∈ X.tensorPower (m + 1) := by
  have hmem : z ⊗ₜ[K] w ∈ (X.tensorPower (m + 1)).map (splitLastEquiv K V m).toLinearMap := by
    rw [map_splitLastEquiv_tensorPower, TensorProduct.range_mapIncl]
    exact Submodule.apply_mem_map₂ (TensorProduct.mk K _ _) hz hw
  rcases hmem with ⟨y, hy, hyz⟩
  have hyeq : (splitLastEquiv K V m).symm (z ⊗ₜ[K] w) = y :=
    (splitLastEquiv K V m).injective (by simpa using hyz.symm)
  exact hyeq ▸ hy

private theorem map_contractLast_tensorPower_le (Y : Submodule K V) (φ : Module.Dual K V) (m : ℕ) :
    (Y.tensorPower (m + 1)).map (contractLast φ m) ≤ Y.tensorPower m := by
  rintro _ ⟨y, hy, rfl⟩
  have hy' : splitLastEquiv K V m y ∈ LinearMap.range (TensorProduct.mapIncl (Y.tensorPower m) Y) :=
    (map_splitLastEquiv_tensorPower Y m) ▸ Submodule.mem_map_of_mem hy
  rcases hy' with ⟨u, hu⟩
  change LinearMap.tensorComponent φ (splitLastEquiv K V m y) ∈ Y.tensorPower m
  rw [← hu, TensorProduct.mapIncl, LinearMap.tensorComponent_map]
  exact (LinearMap.tensorComponent (φ ∘ₗ Y.subtype) u).property

private theorem map_contractLast_tensorPower_eq_bot {Y : Submodule K V} {φ : Module.Dual K V}
    (hφ : ∀ u ∈ Y, φ u = 0) (m : ℕ) :
    (Y.tensorPower (m + 1)).map (contractLast φ m) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨y, hy, rfl⟩
  have hy' : splitLastEquiv K V m y ∈ LinearMap.range (TensorProduct.mapIncl (Y.tensorPower m) Y) :=
    (map_splitLastEquiv_tensorPower Y m) ▸ Submodule.mem_map_of_mem hy
  rcases hy' with ⟨u, hu⟩
  change LinearMap.tensorComponent φ (splitLastEquiv K V m y) ∈ (⊥ : Submodule K (⨂[K]^m V))
  have hcomp0 : φ ∘ₗ Y.subtype = 0 := LinearMap.ext fun x ↦ hφ x.val x.property
  rw [← hu, TensorProduct.mapIncl, LinearMap.tensorComponent_map, hcomp0, map_zero,
    LinearMap.zero_apply, map_zero]
  exact Submodule.zero_mem _

private theorem exists_dual_apply_eq_one_of_notMem {U : Submodule K V} {w : V} (hw : w ∉ U) :
    ∃ φ : Module.Dual K V, φ w = 1 ∧ ∀ u ∈ U, φ u = 0 := by
  obtain ⟨φ, hφU, hφw⟩ := LinearMap.exists_extend_of_notMem (0 : ↥U →ₗ[K] K) hw (1 : K)
  exact ⟨φ, hφw, fun u hu ↦ DFunLike.congr_fun hφU ⟨u, hu⟩⟩

private theorem exists_mem_tensorPower_ne_zero {X : Submodule K V} {w : V} (hwX : w ∈ X)
    {φ : Module.Dual K V} (hφw : φ w = 1) :
    ∀ k : ℕ, ∃ z ∈ X.tensorPower k, z ≠ 0
  | 0 =>
      ⟨TensorPower.algebraMap₀ (1 : K), X.tensorPower_zero.symm ▸ Submodule.mem_top,
        fun h ↦ one_ne_zero ((TensorPower.algebraMap₀ (R := K) (M := V)).injective
          (h.trans (map_zero _).symm))⟩
  | k + 1 => by
      obtain ⟨z, hz, hz0⟩ := exists_mem_tensorPower_ne_zero hwX hφw k
      refine ⟨(splitLastEquiv K V k).symm (z ⊗ₜ[K] w),
        splitLastEquiv_symm_tmul_mem_tensorPower hz hwX, fun h0 ↦ hz0 ?_⟩
      simpa [contractLast_symm_tmul, hφw] using congrArg (contractLast φ k) h0

/-- Sum-inclusion dichotomy for subspace tensor powers over a field $K$: for a finite index set
$J$ and $n \ge \max(|J|, 1)$, if $X^{\otimes n} \le \bigsqcup_{j \in J} U_j^{\otimes n}$, then
either $X = \bot$ or $X \le U_j$ for some $j \in J$. -/
theorem Submodule.eq_bot_or_exists_le_of_tensorPower_le_biSup {ι : Type*} (J : Finset ι)
    (U : ι → Submodule K V) (X : Submodule K V) {n : ℕ} (hn : max J.card 1 ≤ n)
    (hle : X.tensorPower n ≤ ⨆ j ∈ J, (U j).tensorPower n) :
    X = ⊥ ∨ ∃ j ∈ J, X ≤ U j := by
  classical
  induction J using Finset.induction generalizing n with
  | empty =>
      left
      simp only [Finset.notMem_empty, iSup_false, iSup_bot] at hle
      by_contra hX
      obtain ⟨w, hwX, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
      obtain ⟨φ, hφw, -⟩ := exists_dual_apply_eq_one_of_notMem
        (U := (⊥ : Submodule K V)) (w := w) (by simpa using hw0)
      obtain ⟨z, hz, hz0⟩ := exists_mem_tensorPower_ne_zero hwX hφw n
      exact hz0 ((Submodule.mem_bot K).mp (hle hz))
  | @insert j₀ J hj₀ ih =>
      by_cases hXj₀ : X ≤ U j₀
      · exact Or.inr ⟨j₀, Finset.mem_insert_self j₀ J, hXj₀⟩
      · obtain ⟨w, hwX, hwU⟩ := Set.not_subset.mp hXj₀
        obtain ⟨φ, hφw, hφU⟩ := exists_dual_apply_eq_one_of_notMem hwU
        have hcard : (insert j₀ J).card ≤ n := le_of_max_le_left hn
        rw [Finset.card_insert_of_notMem hj₀] at hcard
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rcases J.eq_empty_or_nonempty with rfl | hJ
        · exfalso
          obtain ⟨z, hz, hz0⟩ := exists_mem_tensorPower_ne_zero hwX hφw m
          have hzw : (splitLastEquiv K V m).symm (z ⊗ₜ[K] w) ∈ (U j₀).tensorPower (m + 1) := by
            simpa using hle (splitLastEquiv_symm_tmul_mem_tensorPower hz hwX)
          have hmem_bot : contractLast φ m ((splitLastEquiv K V m).symm (z ⊗ₜ[K] w)) ∈
              (⊥ : Submodule K (⨂[K]^m V)) :=
            map_contractLast_tensorPower_eq_bot hφU m ▸ Submodule.mem_map_of_mem hzw
          rw [contractLast_symm_tmul, hφw, one_smul] at hmem_bot
          exact hz0 ((Submodule.mem_bot K).mp hmem_bot)
        · have hm_max : max J.card 1 ≤ m :=
            max_le (by omega) (le_trans (Finset.Nonempty.card_pos hJ) (by omega))
          have hle_m : X.tensorPower m ≤ ⨆ j ∈ J, (U j).tensorPower m := by
            intro z hz
            have hzw : (splitLastEquiv K V m).symm (z ⊗ₜ[K] w) ∈
                ⨆ j ∈ insert j₀ J, (U j).tensorPower (m + 1) :=
              hle (splitLastEquiv_symm_tmul_mem_tensorPower hz hwX)
            have hmap : z ∈
                (⨆ j ∈ insert j₀ J, (U j).tensorPower (m + 1)).map (contractLast φ m) := by
              simpa [contractLast_symm_tmul, hφw] using
                Submodule.mem_map_of_mem (f := contractLast φ m) hzw
            refine (?_ : (⨆ j ∈ insert j₀ J, (U j).tensorPower (m + 1)).map (contractLast φ m) ≤
              ⨆ j ∈ J, (U j).tensorPower m) hmap
            rw [Submodule.map_le_iff_le_comap]
            refine iSup₂_le fun j hj ↦ ?_
            rw [← Submodule.map_le_iff_le_comap]
            rcases Finset.mem_insert.mp hj with rfl | hjJ
            · rw [map_contractLast_tensorPower_eq_bot hφU m]
              exact bot_le
            · exact le_trans (map_contractLast_tensorPower_le (U j) φ m)
                (le_biSup (fun k ↦ (U k).tensorPower m) hjJ)
          rcases ih hm_max hle_m with hbot | ⟨j, hjJ, hXj⟩
          · exact Or.inl hbot
          · exact Or.inr ⟨j, Finset.mem_insert_of_mem hjJ, hXj⟩

/-- Over a field $K$, if
$\bigsqcup_{i \in I} W_i^{\otimes n} \le \bigsqcup_{j \in J} U_j^{\otimes n}$
for all $n \ge 1$ and $J$ is nonempty, then every $W_i$ ($i \in I$) is contained in some $U_j$
($j \in J$). -/
theorem Submodule.exists_le_of_iSup_tensorPower_le {α β : Type*} {I : Finset α} {J : Finset β}
    (hJ : J.Nonempty) {W : α → Submodule K V} {U : β → Submodule K V}
    (hle : ∀ n : ℕ, 1 ≤ n → (⨆ i ∈ I, (W i).tensorPower n) ≤ ⨆ j ∈ J, (U j).tensorPower n)
    {i : α} (hi : i ∈ I) :
    ∃ j ∈ J, W i ≤ U j := by
  have hJpos : 1 ≤ J.card := Finset.Nonempty.card_pos hJ
  have hi_le : (W i).tensorPower J.card ≤ ⨆ j ∈ J, (U j).tensorPower J.card :=
    le_trans (le_biSup (fun k ↦ (W k).tensorPower J.card) hi) (hle J.card hJpos)
  rcases Submodule.eq_bot_or_exists_le_of_tensorPower_le_biSup J U (W i)
      (max_le le_rfl hJpos) hi_le with hbot | ⟨j, hj, hWU⟩
  · obtain ⟨j₀, hj₀⟩ := hJ
    exact ⟨j₀, hj₀, hbot.symm ▸ bot_le⟩
  · exact ⟨j, hj, hWU⟩

/-- Family equality characterization for subspace tensor powers over a field $K$: for nonempty
finite families $(W_i)_{i \in I}$ and $(U_j)_{j \in J}$, their sums of $n$-fold tensor powers
coincide for all $n \ge 1$ if and only if each $W_i$ is contained in some $U_j$ and each $U_j$ is
contained in some $W_i$. -/
theorem Submodule.forall_iSup_tensorPower_eq_iff {α β : Type*} {I : Finset α} {J : Finset β}
    (hI : I.Nonempty) (hJ : J.Nonempty) {W : α → Submodule K V} {U : β → Submodule K V} :
    (∀ n : ℕ, 1 ≤ n → (⨆ i ∈ I, (W i).tensorPower n) = ⨆ j ∈ J, (U j).tensorPower n) ↔
      (∀ i ∈ I, ∃ j ∈ J, W i ≤ U j) ∧ (∀ j ∈ J, ∃ i ∈ I, U j ≤ W i) := by
  refine ⟨fun heq ↦ ⟨fun i hi ↦ Submodule.exists_le_of_iSup_tensorPower_le hJ
      (fun n hn ↦ (heq n hn).le) hi,
    fun j hj ↦ Submodule.exists_le_of_iSup_tensorPower_le hI
      (fun n hn ↦ (heq n hn).ge) hj⟩, ?_⟩
  rintro ⟨hWU, hUW⟩ n _
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (iSup₂_le fun j hj ↦ ?_)
  · obtain ⟨j, hj, hij⟩ := hWU i hi
    exact le_trans (Submodule.tensorPower_mono hij n) (le_biSup (fun k ↦ (U k).tensorPower n) hj)
  · obtain ⟨i, hi, hji⟩ := hUW j hj
    exact le_trans (Submodule.tensorPower_mono hji n) (le_biSup (fun k ↦ (W k).tensorPower n) hi)

end SubspacePowerIntersections

/-! ### Coordinate-line witnesses on $K \times K$ -/

section CoordinateLineWitnesses

variable {K : Type*} [Field K]

/-- Over any field $K$, the $2$-fold tensor powers of the coordinate lines
$L_0 = K \cdot (1, 0)$ and $L_1 = K \cdot (0, 1)$ in $K \times K$ intersect trivially in
$\bigotimes_K^2 (K \times K)$. -/
theorem Submodule.tensorPower_prod_fst_inf_snd_eq_bot :
    (K ∙ ((1, 0) : K × K)).tensorPower 2 ⊓ (K ∙ ((0, 1) : K × K)).tensorPower 2 = ⊥ := by
  refine Submodule.tensorPower_inf_tensorPower_eq_bot ?_ (by decide)
  rw [eq_bot_iff]
  rintro ⟨x, y⟩ ⟨hx0, hx1⟩
  rcases Submodule.mem_span_singleton.mp hx0 with ⟨a, ha⟩
  rcases Submodule.mem_span_singleton.mp hx1 with ⟨b, hb⟩
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk.injEq] at ha hb
  rw [← hb.1, ← ha.2]
  exact Submodule.zero_mem _

/-- Over any field $K$, the $2$-fold tensor power of the first coordinate line
$L_0 = K \cdot (1, 0) \le K \times K$ has finite $K$-dimension $1$. -/
theorem Submodule.finrank_tensorPower_prod_fst :
    Module.finrank K ↥((K ∙ ((1, 0) : K × K)).tensorPower 2) = 1 := by
  have hne : ((1, 0) : K × K) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  rw [Submodule.finrank_tensorPower, finrank_span_singleton hne, one_pow]

/-- Non-commutation witness with suprema: on $K \times K$, $L_0 \sqcup L_1 = \top$ has
$(L_0 \sqcup L_1)^{\otimes 2} = \top$, whereas $L_0^{\otimes 2} \sqcup L_1^{\otimes 2} \ne \top$. -/
theorem Submodule.tensorPower_prod_fst_sup_snd_ne_top :
    (K ∙ ((1, 0) : K × K)).tensorPower 2 ⊔ (K ∙ ((0, 1) : K × K)).tensorPower 2 ≠ ⊤ := by
  intro htop
  have hfin1 : Module.finrank K ↥((K ∙ ((0, 1) : K × K)).tensorPower 2) = 1 := by
    have hne : ((0, 1) : K × K) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
    rw [Submodule.finrank_tensorPower, finrank_span_singleton hne, one_pow]
  have hle := Submodule.finrank_sup_add_finrank_inf_eq
    ((K ∙ ((1, 0) : K × K)).tensorPower 2) ((K ∙ ((0, 1) : K × K)).tensorPower 2)
  rw [htop, Submodule.tensorPower_prod_fst_inf_snd_eq_bot, finrank_top, finrank_bot, add_zero,
    TensorPower.finrank_eq, Module.finrank_prod, Module.finrank_self,
    Submodule.finrank_tensorPower_prod_fst, hfin1] at hle
  omega

end CoordinateLineWitnesses

module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.LinearAlgebra.Transvection.Basic
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# The Fully Deleted Permutation Module

Over a commutative ring $K$ and for $m \in \mathbb{N}$, $\mathfrak{S}_m = \mathrm{Perm}(\mathrm{Fin}
\,m)$ acts on $P_m(K) := (\mathrm{Fin}\,m \to K)$ by $(\sigma \cdot v)(i) = v(\sigma^{-1}(i))$.
Inside $P_m(K)$, the augmentation submodule $U_m(K) = \{v \mid \sum_i v_i = 0\}$ and diagonal line
$D_m(K) = K \cdot \mathbf{1}$ are $\mathfrak{S}_m$-invariant; the **fully deleted permutation
module** is $V_m(K) := U_m(K) / (U_m(K) \cap D_m(K))$. Over a field $K$, $\dim_K V_m(K)$ equals
$m - 1$ when $(m : K) \ne 0$ and $m - 2$ when $m \ge 2$ and $(m : K) = 0$. The dot product on
$U_m(K)$ descends to a nondegenerate $\mathfrak{S}_m$-invariant symmetric bilinear form on $V_m(K)$,
which is alternating in characteristic $2$, where transpositions act as symplectic transvections.
For $m \ge 5$, $V_m(K)$ is faithful and irreducible (even on $\mathfrak{A}_m$), and $\rho(\sigma) -
\mathrm{id}$ has rank $1$ iff $\sigma$ is a transposition—so $\mathfrak{A}_m$ has no transvections.

## Main declarations

- `Equiv.Perm.permActionEquiv`, `Equiv.Perm.zeroSumSubmodule`, `Equiv.Perm.diagSubmodule`,
  `Equiv.Perm.diagInZeroSum`, `Equiv.Perm.FullyDeletedModule`, `Equiv.Perm.toFullyDeleted`,
  `Equiv.Perm.rootVec`: permutation action, submodules, quotient $V_m(K)$, and root vectors.
- `Equiv.Perm.finrank_zeroSumSubmodule`, `Equiv.Perm.finrank_fullyDeletedModule`,
  `Equiv.Perm.finrank_fullyDeletedModule_of_cast_ne_zero`,
  `Equiv.Perm.finrank_fullyDeletedModule_of_cast_eq_zero`,
  `Equiv.Perm.finrank_fullyDeletedModule_of_odd`, `Equiv.Perm.finrank_fullyDeletedModule_of_even`:
  exact dimension formulas.
- `Equiv.Perm.fullyDeletedAction`, `Equiv.Perm.fullyDeletedImage`,
  `Equiv.Perm.fullyDeletedAltImage`, `Equiv.Perm.ker_fullyDeletedAction_eq_bot_of_cast_ne_zero`,
  `Equiv.Perm.ker_fullyDeletedAction_eq_bot`, `Equiv.Perm.fullyDeletedAction_injective`:
  induced action, group images, and faithfulness.
- `Equiv.Perm.fullyDeletedForm`, `Equiv.Perm.fullyDeletedForm_isSymm`,
  `Equiv.Perm.fullyDeletedForm_invariant`, `Equiv.Perm.fullyDeletedForm_nondegenerate`,
  `Equiv.Perm.fullyDeletedForm_isAlt`: invariant nondegenerate symmetric/alternating form.
- `Equiv.Perm.fullyDeletedAction_swap_apply`,
  `Equiv.Perm.fullyDeletedAction_swap_mem_transvections`,
  `Equiv.Perm.finrank_range_sub_id_permActionEquiv`,
  `Equiv.Perm.finrank_range_sub_id_fullyDeletedAction_le`,
  `Equiv.Perm.finrank_range_sub_id_fullyDeletedAction_swap`,
  `Equiv.Perm.finrank_range_sub_id_fullyDeletedAction_double_swap`,
  `Equiv.Perm.finrank_range_sub_id_fullyDeletedAction_of_isThreeCycle`,
  `Equiv.Perm.finrank_range_sub_id_fullyDeletedAction_eq_one_iff`,
  `Equiv.Perm.finrank_range_sub_id_fullyDeletedAction_ne_one_of_mem_alternatingGroup`:
  transvections and residual-rank characterization.
- `Equiv.Perm.eq_bot_or_top_of_invariant_fullyDeletedAction`,
  `Equiv.Perm.eq_bot_or_top_of_invariant_fullyDeletedAction_alternating`: irreducibility.
- `Equiv.Perm.finrank_fullyDeletedModule_zmod2_four`,
  `Equiv.Perm.double_swap_mem_ker_fullyDeletedAction_zmod2_four`,
  `Equiv.Perm.finrank_fullyDeletedModule_zmod2_five`,
  `Equiv.Perm.ker_fullyDeletedAction_zmod2_five`,
  `Equiv.Perm.finrank_range_sub_id_swap_zmod2_five`,
  `Equiv.Perm.finrank_range_sub_id_double_swap_zmod2_five`: concrete $\mathbb{F}_2$ witnesses.

## References

* Coen del Valle, Nick Gill, Pablo Spiga, *On the maximum relational complexity of affine
  groups*, arXiv:2610.20077 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Equiv.Perm

open LinearMap

section PermAction

variable (K : Type*) [Semiring K] (m : ℕ)

/-- Standard left permutation action of $\mathfrak{S}_m$ on $K^m$ via $v \mapsto v \circ
\sigma^{-1}$. -/
def permActionEquiv : Equiv.Perm (Fin m) →* ((Fin m → K) ≃ₗ[K] (Fin m → K)) where
  toFun σ := LinearEquiv.funCongrLeft K K σ.symm
  map_one' := by ext v i; rfl
  map_mul' _ _ := by ext v i; rfl

theorem permActionEquiv_def (σ : Equiv.Perm (Fin m)) :
    permActionEquiv K m σ = LinearEquiv.funCongrLeft K K σ.symm := rfl

@[simp, grind =]
theorem permActionEquiv_apply (σ : Equiv.Perm (Fin m)) (v : Fin m → K) (i : Fin m) :
    permActionEquiv K m σ v i = v (σ.symm i) := rfl

@[simp]
theorem permActionEquiv_single (σ : Equiv.Perm (Fin m)) (i : Fin m) (c : K) :
    permActionEquiv K m σ (Pi.single i c) = Pi.single (σ i) c := by
  ext j; simp only [permActionEquiv_apply, Pi.single_apply]
  by_cases h : j = σ i
  · subst h; simp
  · simp [h, show σ.symm j ≠ i from fun h0 ↦ h (by rw [← h0, Equiv.apply_symm_apply])]

end PermAction

section Submodules

variable (K : Type*) [CommSemiring K] (m : ℕ)

/-- Augmentation (zero-sum) submodule $U_m(K) = \{v \in K^m \mid \sum_i v_i = 0\}$. -/
def zeroSumSubmodule : Submodule K (Fin m → K) where
  carrier := {v : Fin m → K | ∑ i : Fin m, v i = 0}
  add_mem' {u v} hu hv := by
    change ∑ i : Fin m, (u i + v i) = 0; rw [Finset.sum_add_distrib, hu, hv, add_zero]
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    change ∑ i : Fin m, c * v i = 0; rw [← Finset.mul_sum, hv, mul_zero]

@[simp, grind =]
theorem mem_zeroSumSubmodule_iff {v : Fin m → K} :
    v ∈ zeroSumSubmodule K m ↔ ∑ i : Fin m, v i = 0 := Iff.rfl

/-- Diagonal (constant-vector) submodule $D_m(K) = K \cdot \mathbf{1} \le K^m$. -/
def diagSubmodule : Submodule K (Fin m → K) :=
  Submodule.span K {fun _ : Fin m ↦ (1 : K)}

theorem diagSubmodule_def :
    diagSubmodule K m = Submodule.span K {fun _ : Fin m ↦ (1 : K)} := rfl

@[simp, grind =]
theorem mem_diagSubmodule_iff {v : Fin m → K} :
    v ∈ diagSubmodule K m ↔ ∃ c : K, ∀ i : Fin m, v i = c := by
  rw [diagSubmodule, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, h⟩ ↦ ⟨c, fun i ↦ by rw [← h]; simp⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, funext fun i ↦ by simp [hc i]⟩⟩

/-- Intersection $U_m(K) \cap D_m(K)$ viewed as a submodule of $U_m(K)$. -/
def diagInZeroSum : Submodule K (zeroSumSubmodule K m) :=
  (diagSubmodule K m).comap (zeroSumSubmodule K m).subtype

theorem diagInZeroSum_def :
    diagInZeroSum K m = (diagSubmodule K m).comap (zeroSumSubmodule K m).subtype := rfl

@[simp, grind =]
theorem mem_diagInZeroSum_iff {u : zeroSumSubmodule K m} :
    u ∈ diagInZeroSum K m ↔ (u : Fin m → K) ∈ diagSubmodule K m := Iff.rfl

theorem permActionEquiv_mem_zeroSumSubmodule (σ : Equiv.Perm (Fin m)) {v : Fin m → K}
    (hv : v ∈ zeroSumSubmodule K m) : permActionEquiv K m σ v ∈ zeroSumSubmodule K m := by
  rw [mem_zeroSumSubmodule_iff] at hv ⊢; exact (Equiv.sum_comp σ.symm v).trans hv

theorem permActionEquiv_mem_diagSubmodule (σ : Equiv.Perm (Fin m)) {v : Fin m → K}
    (hv : v ∈ diagSubmodule K m) : permActionEquiv K m σ v ∈ diagSubmodule K m := by
  rw [mem_diagSubmodule_iff] at hv ⊢; obtain ⟨c, hc⟩ := hv; exact ⟨c, fun i ↦ hc (σ.symm i)⟩

end Submodules

section FieldInclusion

variable {K : Type*} [Field K] {m : ℕ}

/-- Over a field $K$, $D_m(K) \le U_m(K)$ holds if and only if $(m : K) = 0$. -/
theorem diagSubmodule_le_zeroSumSubmodule_iff :
    diagSubmodule K m ≤ zeroSumSubmodule K m ↔ (m : K) = 0 := by
  refine ⟨fun hle ↦ ?_, fun hm _ hv ↦ ?_⟩
  · have h1 := hle ((mem_diagSubmodule_iff K m).mpr ⟨1, fun _ ↦ rfl⟩)
    simpa using (mem_zeroSumSubmodule_iff K m).mp h1
  · obtain ⟨c, hc⟩ := (mem_diagSubmodule_iff K m).mp hv
    rw [mem_zeroSumSubmodule_iff]; simp [hc, hm]

end FieldInclusion

section FullyDeletedDef

variable (K : Type*) [CommRing K] (m : ℕ)

/-- The **fully deleted permutation module** $V_m(K) := U_m(K) / (U_m(K) \cap D_m(K))$. -/
abbrev FullyDeletedModule : Type _ := (zeroSumSubmodule K m) ⧸ (diagInZeroSum K m)

/-- Canonical quotient map $U_m(K) \to V_m(K)$. -/
def toFullyDeleted : zeroSumSubmodule K m →ₗ[K] FullyDeletedModule K m := (diagInZeroSum K m).mkQ

theorem toFullyDeleted_def : toFullyDeleted K m = (diagInZeroSum K m).mkQ := rfl

theorem toFullyDeleted_surjective : Function.Surjective (toFullyDeleted K m) :=
  Submodule.mkQ_surjective _

@[simp, grind =]
theorem toFullyDeleted_eq_zero_iff (u : zeroSumSubmodule K m) :
    toFullyDeleted K m u = 0 ↔ (u : Fin m → K) ∈ diagSubmodule K m := by
  rw [toFullyDeleted, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_diagInZeroSum_iff]

/-- Standard root vector $e_a - e_b \in U_m(K)$ for $a, b \in \mathrm{Fin}\,m$. -/
def rootVec (a b : Fin m) : zeroSumSubmodule K m :=
  ⟨Pi.single a (1 : K) - Pi.single b (1 : K), by rw [mem_zeroSumSubmodule_iff]; simp⟩

@[simp, grind =]
theorem rootVec_coe (a b : Fin m) :
    (rootVec K m a b : Fin m → K) = Pi.single a (1 : K) - Pi.single b (1 : K) := rfl

/-- Linear endomorphism of $U_m(K)$ induced by $\sigma \in \mathfrak{S}_m$. -/
def permZeroSumMap (σ : Equiv.Perm (Fin m)) :
    zeroSumSubmodule K m →ₗ[K] zeroSumSubmodule K m where
  toFun u := ⟨permActionEquiv K m σ u.val, permActionEquiv_mem_zeroSumSubmodule K m σ u.property⟩
  map_add' u v := Subtype.ext (map_add (permActionEquiv K m σ) u.val v.val)
  map_smul' c u := Subtype.ext (map_smul (permActionEquiv K m σ) c u.val)

/-- Linear endomorphism of $V_m(K)$ induced by $\sigma \in \mathfrak{S}_m$. -/
def permFullyDeletedMap (σ : Equiv.Perm (Fin m)) :
    FullyDeletedModule K m →ₗ[K] FullyDeletedModule K m :=
  Submodule.mapQ (diagInZeroSum K m) (diagInZeroSum K m) (permZeroSumMap K m σ) fun _ hu ↦
    permActionEquiv_mem_diagSubmodule K m σ hu

@[simp]
theorem permFullyDeletedMap_apply_toFullyDeleted (σ : Equiv.Perm (Fin m))
    (u : zeroSumSubmodule K m) :
    permFullyDeletedMap K m σ (toFullyDeleted K m u) =
      toFullyDeleted K m ⟨permActionEquiv K m σ u.val,
        permActionEquiv_mem_zeroSumSubmodule K m σ u.property⟩ := rfl

/-- Induced $\mathfrak{S}_m$-representation on $V_m(K)$. -/
def fullyDeletedAction :
    Equiv.Perm (Fin m) →* (FullyDeletedModule K m ≃ₗ[K] FullyDeletedModule K m) where
  toFun σ :=
    LinearEquiv.ofLinearMap (permFullyDeletedMap K m σ) (permFullyDeletedMap K m σ⁻¹)
      (LinearMap.ext fun x ↦ by
        obtain ⟨u, rfl⟩ := toFullyDeleted_surjective K m x
        change permFullyDeletedMap K m σ (permFullyDeletedMap K m σ⁻¹ (toFullyDeleted K m u)) =
          toFullyDeleted K m u
        rw [permFullyDeletedMap_apply_toFullyDeleted, permFullyDeletedMap_apply_toFullyDeleted]
        exact congrArg (toFullyDeleted K m) (Subtype.ext (funext fun i ↦ by
          dsimp only; rw [permActionEquiv_apply, permActionEquiv_apply, Equiv.Perm.inv_def]; simp)))
      (LinearMap.ext fun x ↦ by
        obtain ⟨u, rfl⟩ := toFullyDeleted_surjective K m x
        change permFullyDeletedMap K m σ⁻¹ (permFullyDeletedMap K m σ (toFullyDeleted K m u)) =
          toFullyDeleted K m u
        rw [permFullyDeletedMap_apply_toFullyDeleted, permFullyDeletedMap_apply_toFullyDeleted]
        exact congrArg (toFullyDeleted K m) (Subtype.ext (funext fun i ↦ by
          dsimp only; rw [permActionEquiv_apply, permActionEquiv_apply, Equiv.Perm.inv_def]; simp)))
  map_one' := LinearEquiv.ext fun x ↦ by
    obtain ⟨u, rfl⟩ := toFullyDeleted_surjective K m x
    change permFullyDeletedMap K m 1 (toFullyDeleted K m u) = toFullyDeleted K m u
    rw [permFullyDeletedMap_apply_toFullyDeleted]
    exact congrArg (toFullyDeleted K m) (Subtype.ext (funext fun i ↦ by
      dsimp only; rw [permActionEquiv_apply]; rfl))
  map_mul' σ τ := LinearEquiv.ext fun x ↦ by
    obtain ⟨u, rfl⟩ := toFullyDeleted_surjective K m x
    rw [mul_apply_eq_comp]
    change permFullyDeletedMap K m (σ * τ) (toFullyDeleted K m u) =
      permFullyDeletedMap K m σ (permFullyDeletedMap K m τ (toFullyDeleted K m u))
    rw [permFullyDeletedMap_apply_toFullyDeleted, permFullyDeletedMap_apply_toFullyDeleted,
      permFullyDeletedMap_apply_toFullyDeleted]
    exact congrArg (toFullyDeleted K m) (Subtype.ext (funext fun i ↦ by
      dsimp only; rw [permActionEquiv_apply, permActionEquiv_apply, permActionEquiv_apply]; rfl))

@[simp, grind =]
theorem fullyDeletedAction_mk (σ : Equiv.Perm (Fin m)) (u : zeroSumSubmodule K m) :
    fullyDeletedAction K m σ (toFullyDeleted K m u) =
      toFullyDeleted K m ⟨permActionEquiv K m σ u.val,
        permActionEquiv_mem_zeroSumSubmodule K m σ u.property⟩ := by
  change permFullyDeletedMap K m σ (toFullyDeleted K m u) = _
  exact permFullyDeletedMap_apply_toFullyDeleted K m σ u

theorem fullyDeletedAction_rootVec (σ : Equiv.Perm (Fin m)) (a b : Fin m) :
    fullyDeletedAction K m σ (toFullyDeleted K m (rootVec K m a b)) =
      toFullyDeleted K m (rootVec K m (σ a) (σ b)) := by
  rw [fullyDeletedAction_mk]; refine congrArg (toFullyDeleted K m) (Subtype.ext ?_)
  change permActionEquiv K m σ (Pi.single a (1 : K) - Pi.single b (1 : K)) =
    Pi.single (σ a) (1 : K) - Pi.single (σ b) (1 : K)
  rw [map_sub, permActionEquiv_single, permActionEquiv_single]

/-- Image of $\mathfrak{S}_m$ in $\mathrm{GL}(V_m(K))$. -/
def fullyDeletedImage : Subgroup (FullyDeletedModule K m ≃ₗ[K] FullyDeletedModule K m) :=
  (fullyDeletedAction K m).range

theorem fullyDeletedImage_def : fullyDeletedImage K m = (fullyDeletedAction K m).range := rfl

/-- Image of $\mathfrak{A}_m$ in $\mathrm{GL}(V_m(K))$. -/
def fullyDeletedAltImage : Subgroup (FullyDeletedModule K m ≃ₗ[K] FullyDeletedModule K m) :=
  (alternatingGroup (Fin m)).map (fullyDeletedAction K m)

theorem fullyDeletedAltImage_def :
    fullyDeletedAltImage K m = (alternatingGroup (Fin m)).map (fullyDeletedAction K m) := rfl

theorem fullyDeletedAltImage_le_fullyDeletedImage :
    fullyDeletedAltImage K m ≤ fullyDeletedImage K m := by rintro _ ⟨σ, -, rfl⟩; exact ⟨σ, rfl⟩

end FullyDeletedDef

section Dimension

variable {K : Type*} [Field K] {m : ℕ}

private def sumCoordLinear (K : Type*) [CommSemiring K] (m : ℕ) : (Fin m → K) →ₗ[K] K where
  toFun v := ∑ i : Fin m, v i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

/-- For $1 \le m$, $\dim_K U_m(K) = m - 1$ over any field $K$. -/
theorem finrank_zeroSumSubmodule (hm : 1 ≤ m) :
    Module.finrank K (zeroSumSubmodule K m) = m - 1 := by
  have hker : LinearMap.ker (sumCoordLinear K m) = zeroSumSubmodule K m := by ext v; rfl
  have hsurj : Function.Surjective (sumCoordLinear K m) := fun c ↦
    ⟨Pi.single ⟨0, hm⟩ c, by simp [sumCoordLinear]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (sumCoordLinear K m)
  rw [LinearMap.range_eq_top.mpr hsurj, hker, finrank_top, Module.finrank_self,
    Module.finrank_pi, Fintype.card_fin] at hrn; omega

private theorem finrank_diagInZeroSum_of_cast_ne_zero (hm : (m : K) ≠ 0) :
    Module.finrank K (diagInZeroSum K m) = 0 := by
  have hbot : diagInZeroSum K m = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu
    obtain ⟨c, hc⟩ := (mem_diagSubmodule_iff K m).mp hu
    have hc' : ∀ i : Fin m, u.val i = c := hc
    have hcm : (m : K) * c = 0 := by simpa [hc'] using (mem_zeroSumSubmodule_iff K m).mp u.property
    have hc0 : c = 0 := (mul_eq_zero.mp hcm).resolve_left hm
    apply Subtype.ext; ext i; rw [hc' i, hc0]; rfl
  rw [hbot, finrank_bot]

private theorem finrank_diagInZeroSum_of_cast_eq_zero (hm : 1 ≤ m) (hchar : (m : K) = 0) :
    Module.finrank K (diagInZeroSum K m) = 1 := by
  let ones : zeroSumSubmodule K m :=
    ⟨fun _ ↦ (1 : K), by rw [mem_zeroSumSubmodule_iff]; simp [hchar]⟩
  have hspan : diagInZeroSum K m = Submodule.span K {ones} := by
    ext u; rw [mem_diagInZeroSum_iff, mem_diagSubmodule_iff, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, Subtype.ext (funext fun i ↦ by simp [ones, hc i])⟩,
      fun ⟨c, h⟩ ↦ ⟨c, fun i ↦ by rw [← h]; simp [ones]⟩⟩
  rw [hspan, finrank_span_singleton fun h0 ↦
    one_ne_zero (congrFun (congrArg Subtype.val h0) ⟨0, hm⟩)]

/-- Over a field $K$, if $1 \le m$ and $(m : K) \ne 0$, then $\dim_K V_m(K) = m - 1$. -/
theorem finrank_fullyDeletedModule_of_cast_ne_zero (hm : 1 ≤ m) (hchar : (m : K) ≠ 0) :
    Module.finrank K (FullyDeletedModule K m) = m - 1 := by
  have hq := (diagInZeroSum K m).finrank_quotient_add_finrank
  rwa [finrank_zeroSumSubmodule hm, finrank_diagInZeroSum_of_cast_ne_zero hchar, add_zero] at hq

/-- Over a field $K$, if $2 \le m$ and $(m : K) = 0$, then $\dim_K V_m(K) = m - 2$. -/
theorem finrank_fullyDeletedModule_of_cast_eq_zero (hm : 2 ≤ m) (hchar : (m : K) = 0) :
    Module.finrank K (FullyDeletedModule K m) = m - 2 := by
  have hq := (diagInZeroSum K m).finrank_quotient_add_finrank
  rw [finrank_zeroSumSubmodule (by omega),
    finrank_diagInZeroSum_of_cast_eq_zero (by omega) hchar] at hq
  change Module.finrank K (FullyDeletedModule K m) + 1 = m - 1 at hq; omega

/-- Combined dimension formula for $V_m(K)$ over any field $K$ ($1 \le m$). -/
theorem finrank_fullyDeletedModule [DecidableEq K] (hm : 1 ≤ m) :
    Module.finrank K (FullyDeletedModule K m) = if (m : K) = 0 then m - 2 else m - 1 := by
  split_ifs with hchar
  · rcases eq_or_ne m 1 with rfl | hne
    · simp at hchar
    · exact finrank_fullyDeletedModule_of_cast_eq_zero (by omega) hchar
  · exact finrank_fullyDeletedModule_of_cast_ne_zero hm hchar

/-- Over a field $K$ of characteristic $2$, if $m$ is odd then $\dim_K V_m(K) = m - 1$. -/
theorem finrank_fullyDeletedModule_of_odd [CharP K 2] (hodd : Odd m) :
    Module.finrank K (FullyDeletedModule K m) = m - 1 := by
  refine finrank_fullyDeletedModule_of_cast_ne_zero (by obtain ⟨k, rfl⟩ := hodd; omega) fun h0 ↦ ?_
  have h2 : 2 ∣ m := (CharP.cast_eq_zero_iff K 2 m).mp h0
  obtain ⟨k, rfl⟩ := hodd; omega

/-- Over a field $K$ of characteristic $2$, if $m$ is even and $2 \le m$ then
$\dim_K V_m(K) = m - 2$. -/
theorem finrank_fullyDeletedModule_of_even [CharP K 2] (heven : Even m) (hm : 2 ≤ m) :
    Module.finrank K (FullyDeletedModule K m) = m - 2 :=
  finrank_fullyDeletedModule_of_cast_eq_zero hm
    ((CharP.cast_eq_zero_iff K 2 m).mpr (even_iff_two_dvd.mp heven))

end Dimension

section Faithfulness

variable {K : Type*} [Field K] {m : ℕ}

private theorem exists_notMem_pair (hm : 3 ≤ m) (a b : Fin m) :
    ∃ k : Fin m, k ≠ a ∧ k ≠ b := by
  have hlt : ({a, b} : Finset (Fin m)).card < Fintype.card (Fin m) := by
    rw [Fintype.card_fin]; exact Finset.card_le_two.trans_lt (by omega)
  obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk.1, hk.2⟩

private theorem exists_notMem_quad (hm : 5 ≤ m) (a b c d : Fin m) :
    ∃ t : Fin m, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ d := by
  let S : Finset (Fin m) := {a, b, c, d}
  have hlt : S.card < Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)) _)).trans_lt
        (by omega)
  obtain ⟨t, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [S, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  exact ⟨t, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩

private theorem eq_one_of_rootVec_eq (hm : 3 ≤ m) {σ : Equiv.Perm (Fin m)}
    (h : ∀ i j : Fin m, i ≠ j →
      (Pi.single (σ i) (1 : K) - Pi.single (σ j) (1 : K) : Fin m → K) =
        Pi.single i (1 : K) - Pi.single j (1 : K)) : σ = 1 := by
  apply Equiv.ext; intro i; simp only [Equiv.Perm.coe_one, id_eq]; by_contra hne
  obtain ⟨j, hji, hjσ⟩ := exists_notMem_pair hm i (σ i)
  have hij := congrFun (h i j hji.symm) (σ i)
  simp only [Pi.sub_apply, Pi.single_apply, ↓reduceIte, σ.injective.ne hji.symm, sub_zero,
    hne, hjσ.symm] at hij
  exact one_ne_zero hij

/-- When $3 \le m$ and $(m : K) \ne 0$, `fullyDeletedAction K m` has trivial kernel. -/
theorem ker_fullyDeletedAction_eq_bot_of_cast_ne_zero (hm : 3 ≤ m) (hchar : (m : K) ≠ 0) :
    (fullyDeletedAction K m).ker = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; intro σ hσ
  refine eq_one_of_rootVec_eq (K := K) hm fun i j _ ↦ ?_
  have hact : fullyDeletedAction K m σ (toFullyDeleted K m (rootVec K m i j)) =
      toFullyDeleted K m (rootVec K m i j) := by rw [MonoidHom.mem_ker] at hσ; rw [hσ]; rfl
  rw [fullyDeletedAction_rootVec, ← sub_eq_zero, ← map_sub, toFullyDeleted_eq_zero_iff] at hact
  obtain ⟨c, hc⟩ := (mem_diagSubmodule_iff K m).mp hact
  have hsum := (mem_zeroSumSubmodule_iff K m).mp (rootVec K m (σ i) (σ j) -
    rootVec K m i j).property
  have hc' : ∀ t : Fin m, (rootVec K m (σ i) (σ j) - rootVec K m i j).val t = c := hc
  have hcm : (m : K) * c = 0 := by simpa [hc'] using hsum
  have hc0 : c = 0 := (mul_eq_zero.mp hcm).resolve_left hchar
  exact sub_eq_zero.mp (funext fun t ↦ (hc' t).trans hc0)

/-- For $5 \le m$ and any field $K$, `fullyDeletedAction K m` has trivial kernel. -/
theorem ker_fullyDeletedAction_eq_bot (hm : 5 ≤ m) : (fullyDeletedAction K m).ker = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; intro σ hσ
  refine eq_one_of_rootVec_eq (K := K) (by omega) fun i j _ ↦ ?_
  have hact : fullyDeletedAction K m σ (toFullyDeleted K m (rootVec K m i j)) =
      toFullyDeleted K m (rootVec K m i j) := by rw [MonoidHom.mem_ker] at hσ; rw [hσ]; rfl
  rw [fullyDeletedAction_rootVec, ← sub_eq_zero, ← map_sub, toFullyDeleted_eq_zero_iff] at hact
  obtain ⟨c, hc⟩ := (mem_diagSubmodule_iff K m).mp hact
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := exists_notMem_quad hm (σ i) (σ j) i j
  have ht0 := hc t
  simp only [Submodule.coe_sub, rootVec_coe, Pi.sub_apply, Pi.single_apply,
    ht1, ht2, ht3, ht4, ↓reduceIte, sub_self] at ht0
  exact sub_eq_zero.mp (funext fun k ↦ (hc k).trans ht0.symm)

/-- For $5 \le m$ and any field $K$, `fullyDeletedAction K m` is injective. -/
theorem fullyDeletedAction_injective (hm : 5 ≤ m) :
    Function.Injective (fullyDeletedAction K m) :=
  (MonoidHom.ker_eq_bot_iff (fullyDeletedAction K m)).mp (ker_fullyDeletedAction_eq_bot hm)

end Faithfulness

section BilinearForm

variable (K : Type*) [CommRing K] (m : ℕ)

/-- Dot product restricted to $U_m(K)$. -/
def zeroSumDotBilin : LinearMap.BilinForm K (zeroSumSubmodule K m) :=
  LinearMap.mk₂ K (fun u v ↦ ∑ i : Fin m, u.val i * v.val i)
    (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [mul_left_comm, Finset.mul_sum])

/-- Natural $\mathfrak{S}_m$-invariant symmetric bilinear form on $V_m(K)$. -/
def fullyDeletedForm : LinearMap.BilinForm K (FullyDeletedModule K m) :=
  (zeroSumDotBilin K m).liftQ₂ (diagInZeroSum K m) (diagInZeroSum K m)
    (fun u hu ↦ by
      rw [LinearMap.mem_ker]; ext v; obtain ⟨c, hc⟩ := (mem_diagSubmodule_iff K m).mp hu
      have hc' : ∀ i : Fin m, u.val i = c := hc
      change ∑ i : Fin m, u.val i * v.val i = 0
      simp only [hc', ← Finset.mul_sum, (mem_zeroSumSubmodule_iff K m).mp v.property, mul_zero])
    (fun u hu ↦ by
      rw [LinearMap.mem_ker]; ext v; obtain ⟨c, hc⟩ := (mem_diagSubmodule_iff K m).mp hu
      have hc' : ∀ i : Fin m, u.val i = c := hc
      change ∑ i : Fin m, v.val i * u.val i = 0
      simp only [hc', ← Finset.sum_mul, (mem_zeroSumSubmodule_iff K m).mp v.property, zero_mul])

@[simp, grind =]
theorem fullyDeletedForm_mk (u v : zeroSumSubmodule K m) :
    fullyDeletedForm K m (toFullyDeleted K m u) (toFullyDeleted K m v) =
      ∑ i : Fin m, u.val i * v.val i := rfl

/-- `fullyDeletedForm K m` is symmetric over any commutative ring $K$. -/
theorem fullyDeletedForm_isSymm : (fullyDeletedForm K m).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]; intro x y
  obtain ⟨u, rfl⟩ := toFullyDeleted_surjective K m x
  obtain ⟨v, rfl⟩ := toFullyDeleted_surjective K m y
  rw [fullyDeletedForm_mk, fullyDeletedForm_mk]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- `fullyDeletedForm K m` is $\mathfrak{S}_m$-invariant. -/
theorem fullyDeletedForm_invariant (σ : Equiv.Perm (Fin m)) (x y : FullyDeletedModule K m) :
    fullyDeletedForm K m (fullyDeletedAction K m σ x) (fullyDeletedAction K m σ y) =
      fullyDeletedForm K m x y := by
  obtain ⟨u, rfl⟩ := toFullyDeleted_surjective K m x
  obtain ⟨v, rfl⟩ := toFullyDeleted_surjective K m y
  rw [fullyDeletedAction_mk, fullyDeletedAction_mk, fullyDeletedForm_mk, fullyDeletedForm_mk]
  exact Equiv.sum_comp σ.symm (fun i ↦ u.val i * v.val i)

theorem fullyDeletedForm_rootVec_mk (a b : Fin m) (u : zeroSumSubmodule K m) :
    fullyDeletedForm K m (toFullyDeleted K m (rootVec K m a b)) (toFullyDeleted K m u) =
      u.val a - u.val b := by
  rw [fullyDeletedForm_mk]; simp [rootVec_coe, Pi.single_apply, sub_mul, Finset.sum_sub_distrib]

/-- In characteristic $2$, `fullyDeletedForm K m` is alternating on $V_m(K)$. -/
theorem fullyDeletedForm_isAlt [CharP K 2] : (fullyDeletedForm K m).IsAlt := by
  intro x; obtain ⟨u, rfl⟩ := toFullyDeleted_surjective K m x; rw [fullyDeletedForm_mk]
  have hsq : (∑ i : Fin m, u.val i * u.val i) = (∑ i : Fin m, u.val i) ^ 2 := by
    rw [CharTwo.sum_sq]; exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  rw [hsq, (mem_zeroSumSubmodule_iff K m).mp u.property, zero_pow two_ne_zero]

end BilinearForm

section Nondegenerate

variable {K : Type*} [Field K] {m : ℕ}

/-- Over any field $K$, `fullyDeletedForm K m` is nondegenerate. -/
theorem fullyDeletedForm_nondegenerate : (fullyDeletedForm K m).Nondegenerate := by
  change LinearMap.Nondegenerate (fullyDeletedForm K m)
  rw [LinearMap.IsRefl.nondegenerate_iff_separatingLeft (fullyDeletedForm_isSymm K m).isRefl]
  intro x hx; obtain ⟨u, rfl⟩ := toFullyDeleted_surjective K m x
  rw [toFullyDeleted_eq_zero_iff, mem_diagSubmodule_iff]
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact ⟨0, fun i ↦ Fin.elim0 i⟩
  · refine ⟨u.val ⟨0, hpos⟩, fun i ↦ sub_eq_zero.mp ?_⟩
    have h0 := hx (toFullyDeleted K m (rootVec K m i ⟨0, hpos⟩))
    rwa [(fullyDeletedForm_isSymm K m).eq, fullyDeletedForm_rootVec_mk] at h0

end Nondegenerate

section SwapFormula

variable (K : Type*) [CommRing K] (m : ℕ)

/-- Explicit reflection/transvection formula for $(a\,b) \in \mathfrak{S}_m$ on $V_m(K)$. -/
theorem fullyDeletedAction_swap_apply (a b : Fin m) (x : FullyDeletedModule K m) :
    fullyDeletedAction K m (Equiv.swap a b) x =
      x - fullyDeletedForm K m (toFullyDeleted K m (rootVec K m a b)) x •
        toFullyDeleted K m (rootVec K m a b) := by
  obtain ⟨u, rfl⟩ := toFullyDeleted_surjective K m x
  rw [fullyDeletedAction_mk, fullyDeletedForm_rootVec_mk, ← map_smul, ← map_sub]
  refine congrArg (toFullyDeleted K m) (Subtype.ext (funext fun i ↦ ?_))
  simp only [permActionEquiv_apply, Equiv.symm_swap, Submodule.coe_sub, Submodule.coe_smul,
    rootVec_coe, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases ha : i = a
  · rw [ha]; by_cases hab : a = b
    · rw [hab]; simp
    · simp [hab, Equiv.swap_apply_left]
  · by_cases hb : i = b
    · rw [hb]; simp [show b ≠ a from fun h ↦ ha (hb.trans h), Equiv.swap_apply_right]
    · simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]

/-- In characteristic $2$, every transposition acts on $V_m(K)$ as a symplectic transvection. -/
theorem fullyDeletedAction_swap_mem_transvections [CharP K 2] (a b : Fin m) :
    fullyDeletedAction K m (Equiv.swap a b) ∈
      LinearEquiv.transvections K (FullyDeletedModule K m) := by
  let v : FullyDeletedModule K m := toFullyDeleted K m (rootVec K m a b)
  refine ⟨fullyDeletedForm K m v, v, fullyDeletedForm_isAlt K m v, LinearEquiv.ext fun x ↦ ?_⟩
  rw [fullyDeletedAction_swap_apply, LinearEquiv.transvection.apply, sub_eq_add_neg, ← neg_smul,
    CharTwo.neg_eq]

end SwapFormula

section ResidualRank

private theorem eq_of_sameCycle_of_apply_eq {K : Type*} {m : ℕ} {σ : Equiv.Perm (Fin m)}
    {v : Fin m → K} (hv : ∀ i : Fin m, v (σ i) = v i) {i j : Fin m} (h : σ.SameCycle i j) :
    v i = v j := by
  obtain ⟨k, rfl⟩ := h
  induction k using Int.induction_on with
  | zero => simp
  | succ _ ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.coe_mul, Function.comp_apply, hv, ih]
  | pred _ ih =>
    have hinv : ∀ x, v (σ⁻¹ x) = v x := fun x ↦ by simpa using (hv (σ⁻¹ x)).symm
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.coe_mul, Function.comp_apply,
      hinv, ih]

variable {K : Type*} [Field K] {m : ℕ}

private theorem mem_ker_permActionEquiv_sub_id_iff (σ : Equiv.Perm (Fin m)) (v : Fin m → K) :
    v ∈ LinearMap.ker ((permActionEquiv K m σ).toLinearMap - LinearMap.id) ↔
      ∀ i : Fin m, v (σ i) = v i := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
    sub_eq_zero]
  exact ⟨fun hv i ↦ by simpa [permActionEquiv_apply] using (congrFun hv (σ i)).symm,
    fun hv ↦ funext fun i ↦ by simpa [permActionEquiv_apply] using (hv (σ.symm i)).symm⟩

private noncomputable def kerPermSubIdEquivOrbits (σ : Equiv.Perm (Fin m)) :
    LinearMap.ker ((permActionEquiv K m σ).toLinearMap - LinearMap.id) ≃ₗ[K]
      (Quotient (Equiv.Perm.SameCycle.setoid σ) → K) where
  toFun v := Quotient.lift v.val fun _ _ h ↦
    eq_of_sameCycle_of_apply_eq ((mem_ker_permActionEquiv_sub_id_iff σ v.val).mp v.property) h
  map_add' _ _ := funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
  map_smul' _ _ := funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
  invFun f := ⟨fun i ↦ f (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i),
    (mem_ker_permActionEquiv_sub_id_iff σ _).mpr fun _ ↦ congrArg f (Quotient.sound ⟨-1, by simp⟩)⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  right_inv _ := funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

/-- On $P_m(K) = K^m$, the residual operator $\sigma - \mathrm{id}$ has rank
$m - \mathrm{orbitCount}(\sigma)$. -/
theorem finrank_range_sub_id_permActionEquiv (σ : Equiv.Perm (Fin m)) :
    Module.finrank K (LinearMap.range ((permActionEquiv K m σ).toLinearMap - LinearMap.id)) =
      m - TauCeti.orbitCount σ := by
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
  have hker : Module.finrank K
      (LinearMap.ker ((permActionEquiv K m σ).toLinearMap - LinearMap.id)) =
        TauCeti.orbitCount σ := by
    rw [(kerPermSubIdEquivOrbits (K := K) σ).finrank_eq, Module.finrank_pi,
      ← Nat.card_eq_fintype_card, ← TauCeti.orbitCount_def]
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((permActionEquiv K m σ).toLinearMap - LinearMap.id)
  rw [hker, Module.finrank_pi, Fintype.card_fin] at hrn; omega

private theorem range_permSubId_le_zeroSum (σ : Equiv.Perm (Fin m)) :
    LinearMap.range ((permActionEquiv K m σ).toLinearMap - LinearMap.id) ≤
      zeroSumSubmodule K m := by
  rintro _ ⟨v, rfl⟩; rw [mem_zeroSumSubmodule_iff]
  change ∑ i : Fin m, (v (σ.symm i) - v i) = 0
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ.symm v, sub_self]

/-- The residual rank of $\sigma - \mathrm{id}$ on $V_m(K)$ is at most that on $P_m(K)$. -/
theorem finrank_range_sub_id_fullyDeletedAction_le (σ : Equiv.Perm (Fin m)) :
    Module.finrank K (LinearMap.range ((fullyDeletedAction K m σ).toLinearMap - LinearMap.id)) ≤
      Module.finrank K (LinearMap.range ((permActionEquiv K m σ).toLinearMap - LinearMap.id)) := by
  let T_P : (Fin m → K) →ₗ[K] (Fin m → K) := (permActionEquiv K m σ).toLinearMap - LinearMap.id
  let f := (toFullyDeleted K m).comp (Submodule.inclusion (range_permSubId_le_zeroSum (K := K) σ))
  have hsub : LinearMap.range ((fullyDeletedAction K m σ).toLinearMap - LinearMap.id) ≤
      LinearMap.range f := by
    rintro _ ⟨x, rfl⟩; obtain ⟨u, rfl⟩ := toFullyDeleted_surjective K m x
    refine ⟨⟨T_P u.val, ⟨u.val, rfl⟩⟩, ?_⟩
    change toFullyDeleted K m ⟨permActionEquiv K m σ u.val - u.val, _⟩ =
      fullyDeletedAction K m σ (toFullyDeleted K m u) - toFullyDeleted K m u
    rw [fullyDeletedAction_mk, ← map_sub]; rfl
  exact (Submodule.finrank_mono hsub).trans (LinearMap.finrank_range_le f)

private theorem finrank_range_quot_permSubId_le (σ : Equiv.Perm (Fin m)) :
    Module.finrank K (LinearMap.range ((toFullyDeleted K m).comp
      (Submodule.inclusion (range_permSubId_le_zeroSum (K := K) σ)))) ≤
        Module.finrank K (LinearMap.range
          ((fullyDeletedAction K m σ).toLinearMap - LinearMap.id)) + 1 := by
  let T_P : (Fin m → K) →ₗ[K] (Fin m → K) := (permActionEquiv K m σ).toLinearMap - LinearMap.id
  let T_V : FullyDeletedModule K m →ₗ[K] FullyDeletedModule K m :=
    (fullyDeletedAction K m σ).toLinearMap - LinearMap.id
  let q := (toFullyDeleted K m).comp (Submodule.inclusion (range_permSubId_le_zeroSum (K := K) σ))
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact (Module.finrank_zero_of_subsingleton (R := K) (M := LinearMap.range q)).le.trans
      (Nat.zero_le _)
  · let e₀ : Fin m → K := Pi.single ⟨0, hpos⟩ (1 : K)
    let w₀ : FullyDeletedModule K m := q ⟨T_P e₀, ⟨e₀, rfl⟩⟩
    have hle : LinearMap.range q ≤ LinearMap.range T_V ⊔ Submodule.span K {w₀} := by
      rintro _ ⟨⟨_, ⟨v, rfl⟩⟩, rfl⟩
      let s : K := ∑ i : Fin m, v i
      let u : zeroSumSubmodule K m := ⟨v - s • e₀, by
        rw [mem_zeroSumSubmodule_iff]; simp [s, e₀, Finset.sum_sub_distrib, ← Finset.mul_sum]⟩
      have h1 : q ⟨T_P u.val, ⟨u.val, rfl⟩⟩ = T_V (toFullyDeleted K m u) := by
        change toFullyDeleted K m ⟨permActionEquiv K m σ u.val - u.val, _⟩ =
          fullyDeletedAction K m σ (toFullyDeleted K m u) - toFullyDeleted K m u
        rw [fullyDeletedAction_mk, ← map_sub]; rfl
      have hdecomp : q ⟨T_P v, ⟨v, rfl⟩⟩ = T_V (toFullyDeleted K m u) + s • w₀ := by
        rw [← h1, ← map_smul, ← map_add]; congr 1; apply Subtype.ext
        change T_P v = T_P u.val + s • T_P e₀
        rw [← map_smul, ← map_add, show u.val + s • e₀ = v by simp [u]]
      rw [hdecomp]
      exact Submodule.add_mem_sup ⟨toFullyDeleted K m u, rfl⟩
        (Submodule.smul_mem _ s (Submodule.subset_span (Set.mem_singleton w₀)))
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range T_V) (Submodule.span K {w₀})
    have hspan1 : Module.finrank K (Submodule.span K {w₀}) ≤ 1 :=
      (finrank_span_le_card _).trans (by simp)
    have hmono := Submodule.finrank_mono hle
    change Module.finrank K (LinearMap.range q) ≤ Module.finrank K (LinearMap.range T_V) + 1; omega

private theorem finrank_range_sub_id_perm_le_add_two (σ : Equiv.Perm (Fin m)) :
    Module.finrank K (LinearMap.range ((permActionEquiv K m σ).toLinearMap - LinearMap.id)) ≤
      Module.finrank K
        (LinearMap.range ((fullyDeletedAction K m σ).toLinearMap - LinearMap.id)) + 2 := by
  let q := (toFullyDeleted K m).comp (Submodule.inclusion (range_permSubId_le_zeroSum (K := K) σ))
  have hker_finrank : Module.finrank K (LinearMap.ker q) ≤ 1 := by
    let g : LinearMap.ker q →ₗ[K] diagSubmodule K m :=
      { toFun := fun w ↦ ⟨w.val.val, (toFullyDeleted_eq_zero_iff K m _).mp w.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hginj : Function.Injective g := fun _ _ h ↦ by
      apply Subtype.ext; apply Subtype.ext; exact congrArg (Subtype.val : diagSubmodule K m → _) h
    have hdiag : Module.finrank K (diagSubmodule K m) ≤ 1 := by
      rw [diagSubmodule]; exact (finrank_span_le_card _).trans (by simp)
    exact (LinearMap.finrank_le_finrank_of_injective hginj).trans hdiag
  have hq_rn := LinearMap.finrank_range_add_finrank_ker q
  have hq_le : Module.finrank K (LinearMap.range q) ≤ Module.finrank K
      (LinearMap.range ((fullyDeletedAction K m σ).toLinearMap - LinearMap.id)) + 1 :=
    finrank_range_quot_permSubId_le (K := K) σ
  omega

/-- For any transposition $(a\,b)$ with $a \ne b$ and $3 \le m$, $\rho((a\,b)) - \mathrm{id}$ has
rank $1$ on $V_m(K)$. -/
theorem finrank_range_sub_id_fullyDeletedAction_swap (hm : 3 ≤ m) {a b : Fin m} (hab : a ≠ b) :
    Module.finrank K
      (LinearMap.range ((fullyDeletedAction K m (Equiv.swap a b)).toLinearMap - LinearMap.id)) =
        1 := by
  let v : FullyDeletedModule K m := toFullyDeleted K m (rootVec K m a b)
  let T := (fullyDeletedAction K m (Equiv.swap a b)).toLinearMap - LinearMap.id
  have hle : LinearMap.range T ≤ Submodule.span K {v} := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
      fullyDeletedAction_swap_apply, sub_sub_cancel_left, ← neg_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  have hup : Module.finrank K (LinearMap.range T) ≤ 1 :=
    (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans (by simp))
  have hne : v ≠ 0 := fun h0 ↦ by
    obtain ⟨c, hc⟩ := (mem_diagSubmodule_iff K m).mp ((toFullyDeleted_eq_zero_iff K m _).mp h0)
    obtain ⟨k, hka, hkb⟩ := exists_notMem_pair hm a b
    have hck := hc k; have hca := hc a
    simp only [rootVec_coe, Pi.sub_apply, Pi.single_apply, hka, hkb, ↓reduceIte, sub_self,
      hab, sub_zero] at hck hca
    exact one_ne_zero (hca.trans hck.symm)
  have hnondeg : ∃ x : FullyDeletedModule K m, T x ≠ 0 := by
    by_contra! hall
    refine hne (fullyDeletedForm_nondegenerate.1 v fun x ↦ ?_)
    have hx := hall x
    rw [LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
      fullyDeletedAction_swap_apply, sub_sub_cancel_left, neg_eq_zero, smul_eq_zero] at hx
    exact hx.resolve_right hne
  obtain ⟨x, hx⟩ := hnondeg
  have hpos : 0 < Module.finrank K (LinearMap.range T) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨T x, ⟨x, rfl⟩⟩, fun h ↦ hx (congrArg Subtype.val h)⟩
  change Module.finrank K (LinearMap.range T) = 1; omega

private theorem two_le_finrank_range_of_mem_linearIndependent
    {T : FullyDeletedModule K m →ₗ[K] FullyDeletedModule K m} {w₁ w₂ : FullyDeletedModule K m}
    (h1 : w₁ ∈ LinearMap.range T) (h2 : w₂ ∈ LinearMap.range T)
    (hli : LinearIndependent K ![w₁, w₂]) : 2 ≤ Module.finrank K (LinearMap.range T) := by
  have hspan_le : Submodule.span K (Set.range ![w₁, w₂]) ≤ LinearMap.range T := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · exact h1
    · exact h2
  have hle := Submodule.finrank_mono hspan_le
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at hle

private theorem rootVec_linearIndependent_two_of_ne {a b c d t : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hcd : c ≠ d)
    (hta : t ≠ a) (htb : t ≠ b) (htc : t ≠ c) (htd : t ≠ d) :
    LinearIndependent K ![toFullyDeleted K m (rootVec K m a b),
      toFullyDeleted K m (rootVec K m c d)] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ← map_smul, ← map_add, toFullyDeleted_eq_zero_iff] at hg
  obtain ⟨r, hr⟩ := (mem_diagSubmodule_iff K m).mp hg
  have hrt : r = 0 := by
    have h0 := hr t
    simp only [Submodule.coe_add, Submodule.coe_smul, rootVec_coe, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, Pi.single_apply, hta, htb, htc, htd, ↓reduceIte, sub_self,
      mul_zero, add_zero] at h0; exact h0.symm
  have hra : g 0 = 0 := by
    have h0 := hr a
    simp only [Submodule.coe_add, Submodule.coe_smul, rootVec_coe, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte, hab, hac, had, sub_zero, sub_self,
      mul_one, mul_zero, add_zero, hrt] at h0; exact h0
  have hrc : g 1 = 0 := by
    have h0 := hr c
    simp only [Submodule.coe_add, Submodule.coe_smul, rootVec_coe, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte, hac.symm, hbc.symm, hcd, sub_self,
      sub_zero, mul_zero, mul_one, zero_add, hrt] at h0; exact h0
  intro i; fin_cases i
  · exact hra
  · exact hrc

private theorem rootVec_mem_range_sub_id_of_apply_eq {σ : Equiv.Perm (Fin m)} {x y t : Fin m}
    (hxy : σ x = y) (ht : σ t = t) :
    toFullyDeleted K m (rootVec K m y x) ∈
      LinearMap.range ((fullyDeletedAction K m σ).toLinearMap - LinearMap.id) := by
  refine ⟨toFullyDeleted K m (rootVec K m x t), ?_⟩
  change fullyDeletedAction K m σ (toFullyDeleted K m (rootVec K m x t)) -
    toFullyDeleted K m (rootVec K m x t) = toFullyDeleted K m (rootVec K m y x)
  rw [fullyDeletedAction_rootVec, hxy, ht, ← map_sub]
  exact congrArg (toFullyDeleted K m) (Subtype.ext (funext fun i ↦ by simp [rootVec_coe]))

/-- For a double transposition $(a\,b)(c\,d)$ ($5 \le m$), $\rho((a\,b)(c\,d)) - \mathrm{id}$ has
rank $2$ on $V_m(K)$. -/
theorem finrank_range_sub_id_fullyDeletedAction_double_swap (hm : 5 ≤ m) {a b c d : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Module.finrank K
      (LinearMap.range ((fullyDeletedAction K m (Equiv.swap a b * Equiv.swap c d)).toLinearMap -
        LinearMap.id)) = 2 := by
  let σ : Equiv.Perm (Fin m) := Equiv.swap a b * Equiv.swap c d
  let T : FullyDeletedModule K m →ₗ[K] FullyDeletedModule K m :=
    (fullyDeletedAction K m σ).toLinearMap - LinearMap.id
  have hup : Module.finrank K (LinearMap.range T) ≤ 2 := by
    have hle : Module.finrank K (LinearMap.range T) ≤
        Module.finrank K (LinearMap.range ((permActionEquiv K m σ).toLinearMap - LinearMap.id)) :=
      finrank_range_sub_id_fullyDeletedAction_le (K := K) σ
    rw [finrank_range_sub_id_permActionEquiv] at hle
    have horb1 : TauCeti.orbitCount (Equiv.swap c d) + 1 = m := by
      simpa using TauCeti.orbitCount_swap_add_one hcd
    have hnot : ¬ (Equiv.swap c d).SameCycle a b := fun ⟨k, hk⟩ ↦
      hab ((Function.IsFixedPt.perm_zpow (Equiv.swap_apply_of_ne_of_ne hac had) k).symm.trans hk)
    have horb2 : TauCeti.orbitCount σ + 1 = TauCeti.orbitCount (Equiv.swap c d) :=
      TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot
    omega
  obtain ⟨t, hta, htb, htc, htd⟩ := exists_notMem_quad hm a b c d
  have hσb : σ b = a := by simp [σ, Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_right]
  have hσd : σ d = c := by
    simp [σ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have hσt : σ t = t := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne htc htd, Equiv.swap_apply_of_ne_of_ne hta htb]
  exact le_antisymm hup (two_le_finrank_range_of_mem_linearIndependent
    (rootVec_mem_range_sub_id_of_apply_eq hσb hσt) (rootVec_mem_range_sub_id_of_apply_eq hσd hσt)
    (rootVec_linearIndependent_two_of_ne hab hac had hbc hcd hta htb htc htd))

/-- For a $3$-cycle $\sigma \in \mathfrak{S}_m$ ($5 \le m$), $\rho(\sigma) - \mathrm{id}$ has rank
$2$ on $V_m(K)$. -/
theorem finrank_range_sub_id_fullyDeletedAction_of_isThreeCycle (hm : 5 ≤ m)
    {σ : Equiv.Perm (Fin m)} (hσ : σ.IsThreeCycle) :
    Module.finrank K
      (LinearMap.range ((fullyDeletedAction K m σ).toLinearMap - LinearMap.id)) = 2 := by
  let T : FullyDeletedModule K m →ₗ[K] FullyDeletedModule K m :=
    (fullyDeletedAction K m σ).toLinearMap - LinearMap.id
  have hup : Module.finrank K (LinearMap.range T) ≤ 2 := by
    have hle : Module.finrank K (LinearMap.range T) ≤
        Module.finrank K (LinearMap.range ((permActionEquiv K m σ).toLinearMap - LinearMap.id)) :=
      finrank_range_sub_id_fullyDeletedAction_le (K := K) σ
    rw [finrank_range_sub_id_permActionEquiv] at hle
    have hcard := σ.orbitCount_eq_card_parts_partition
    have hparts : σ.partition.parts = {3} + Multiset.replicate (m - 3) 1 := by
      rw [Equiv.Perm.parts_partition, hσ.cycleType, hσ.card_supportFinset, Fintype.card_fin]
    rw [hparts, Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate] at hcard; omega
  obtain ⟨a, ha⟩ : σ.supportFinset.Nonempty :=
    Finset.ne_empty_iff_nonempty.mp (supportFinset_eq_empty_iff.not.mpr hσ.ne_one)
  let b := σ a; let c := σ b
  have hsupp : σ.supportFinset = {a, b, c} := (hσ.supportFinset_eq_iff_mem_supportFinset).mpr ha
  have hab : a ≠ b := (mem_supportFinset_iff.mp ha).symm
  have hbc : b ≠ c := fun h ↦ hab (σ.injective h)
  have hac : a ≠ c := fun h ↦ by
    have hcard3 := hσ.card_supportFinset; rw [hsupp, ← h] at hcard3
    have heq : ({a, b, a} : Finset (Fin m)) = {a, b} := by ext x; simp; tauto
    rw [heq] at hcard3; have := Finset.card_le_two (a := a) (b := b); omega
  obtain ⟨t, hta, htb, htc, _⟩ := exists_notMem_quad hm a b c a
  have hσt : σ t = t := by
    by_contra h; have hmem : t ∈ σ.supportFinset := mem_supportFinset_iff.mpr h
    rw [hsupp] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> contradiction
  have hli := rootVec_linearIndependent_two_of_ne (K := K) hbc.symm hac.symm hbc.symm hab.symm hab
    htc htb hta htb
  have hmem_ab : toFullyDeleted K m (rootVec K m a b) ∈ LinearMap.range T := by
    have hmem_ba := rootVec_mem_range_sub_id_of_apply_eq (K := K) (x := a) (y := b) rfl hσt
    have hneg := Submodule.neg_mem _ hmem_ba
    rwa [← map_neg, show -(rootVec K m b a) = rootVec K m a b by
      exact Subtype.ext (funext fun i ↦ by simp [rootVec_coe])] at hneg
  exact le_antisymm hup (two_le_finrank_range_of_mem_linearIndependent
    (rootVec_mem_range_sub_id_of_apply_eq (x := b) (y := c) rfl hσt) hmem_ab hli)

private theorem prod_of_cycleFactorsFinset_eq_pair {σ τ₁ τ₂ : Equiv.Perm (Fin m)}
    (hne : τ₁ ≠ τ₂) (hcf : σ.cycleFactorsFinset = {τ₁, τ₂}) : τ₁ * τ₂ = σ := by
  have hlist : ([τ₁, τ₂] : List (Equiv.Perm (Fin m))).toFinset = σ.cycleFactorsFinset := by
    rw [hcf]; ext x; simp
  have hnodup : ([τ₁, τ₂] : List (Equiv.Perm (Fin m))).Nodup := by simp [hne]
  simpa using ((Equiv.Perm.cycleFactorsFinset_eq_list_toFinset hnodup).mp hlist.symm).2.2

private theorem prod_of_cycleFactorsFinset_eq_triple {σ c₁ c₂ c₃ : Equiv.Perm (Fin m)}
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hcf : σ.cycleFactorsFinset = {c₁, c₂, c₃}) : c₁ * (c₂ * c₃) = σ := by
  have hlist : ([c₁, c₂, c₃] : List (Equiv.Perm (Fin m))).toFinset = σ.cycleFactorsFinset := by
    rw [hcf]; ext x; simp
  have hnodup : ([c₁, c₂, c₃] : List (Equiv.Perm (Fin m))).Nodup := by simp [h12, h13, h23]
  simpa [mul_assoc] using
    ((Equiv.Perm.cycleFactorsFinset_eq_list_toFinset hnodup).mp hlist.symm).2.2

private theorem two_mul_card_le_sum_cycleType (σ : Equiv.Perm (Fin m)) :
    2 * σ.cycleType.card ≤ σ.cycleType.sum := by
  have h := Multiset.card_nsmul_le_sum (s := σ.cycleType) (a := 2) fun _ hx ↦
    Equiv.Perm.two_le_of_mem_cycleType hx
  rw [smul_eq_mul, mul_comm] at h; exact h

private theorem cycleType_diff_eq (σ : Equiv.Perm (Fin m)) :
    σ.cycleType.sum - σ.cycleType.card = m - TauCeti.orbitCount σ := by
  have horb := σ.orbitCount_eq_card_parts_partition
  have hparts : σ.partition.parts = σ.cycleType + Multiset.replicate (m - σ.cycleType.sum) 1 := by
    rw [Equiv.Perm.parts_partition, Equiv.Perm.sum_cycleType, Fintype.card_fin]
  have hle_sum : σ.cycleType.sum ≤ m := by simpa [Fintype.card_fin] using σ.sum_cycleType_le
  rw [hparts, Multiset.card_add, Multiset.card_replicate] at horb
  have := two_mul_card_le_sum_cycleType σ; omega

private theorem isThreeCycle_or_double_swap_of_sub_orbitCount_eq_two
    {σ : Equiv.Perm (Fin m)} (h : m - TauCeti.orbitCount σ = 2) :
    σ.IsThreeCycle ∨ ∃ a b c d : Fin m,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        σ = Equiv.swap a b * Equiv.swap c d := by
  have hdiff : σ.cycleType.sum - σ.cycleType.card = 2 := (cycleType_diff_eq σ).trans h
  have h2 := two_mul_card_le_sum_cycleType σ
  have hcard_pos : 0 < σ.cycleType.card := by
    by_contra h0; rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)] at hdiff; simp at hdiff
  rcases (by omega : σ.cycleType.card = 1 ∨ σ.cycleType.card = 2) with h1 | h2c
  · left; obtain ⟨k, hk⟩ := Multiset.card_eq_one.mp h1
    rw [hk, Multiset.sum_singleton, Multiset.card_singleton] at hdiff
    rw [Equiv.Perm.IsThreeCycle, hk, show k = 3 by omega]
  · right; obtain ⟨k₁, k₂, hpair⟩ := Multiset.card_eq_two.mp h2c
    have hk1 : 2 ≤ k₁ := Equiv.Perm.two_le_of_mem_cycleType (by rw [hpair]; simp)
    have hk2 : 2 ≤ k₂ := Equiv.Perm.two_le_of_mem_cycleType (by rw [hpair]; simp)
    rw [hpair, Multiset.sum_pair, Multiset.card_pair] at hdiff
    have hct : σ.cycleType = {2, 2} := by rw [hpair, show k₁ = 2 by omega, show k₂ = 2 by omega]
    have hcf_card : σ.cycleFactorsFinset.card = 2 := by
      have := congrArg Multiset.card (Equiv.Perm.cycleType_def σ)
      rw [hct, Multiset.card_pair, Multiset.card_map] at this; exact this.symm
    obtain ⟨τ₁, τ₂, hne, hcf⟩ := Finset.card_eq_two.mp hcf_card
    have hdisj := σ.cycleFactorsFinset_pairwise_disjoint (by rw [hcf]; simp) (by rw [hcf]; simp) hne
    have hprod : τ₁ * τ₂ = σ := prod_of_cycleFactorsFinset_eq_pair hne hcf
    have hcyc1 : τ₁.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (by rw [hcf]; simp)).1
    have hcyc2 : τ₂.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (by rw [hcf]; simp)).1
    have hlen : τ₁.supportFinset.card = 2 ∧ τ₂.supportFinset.card = 2 := by
      have hct' := hdisj.cycleType_mul; rw [hprod, hct, hcyc1.cycleType, hcyc2.cycleType] at hct'
      have hsum := congrArg Multiset.sum hct'
      simp only [Multiset.sum_pair, Multiset.sum_add, Multiset.sum_singleton] at hsum
      have := hcyc1.two_le_card_supportFinset; have := hcyc2.two_le_card_supportFinset; omega
    obtain ⟨a, b, hab, rfl⟩ := card_supportFinset_eq_two.mp hlen.1
    obtain ⟨c, d, hcd, rfl⟩ := card_supportFinset_eq_two.mp hlen.2
    have hd' : _root_.Disjoint (Equiv.swap a b).supportFinset (Equiv.swap c d).supportFinset :=
      disjoint_iff_disjoint_supportFinset.mp hdisj
    rw [supportFinset_swap hab, supportFinset_swap hcd] at hd'
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hd'
    exact ⟨a, b, c, d, hab, hd'.1.1, hd'.1.2, hd'.2.1, hd'.2.2, hcd, hprod.symm⟩

private theorem isSwap_of_sub_orbitCount_eq_one {σ : Equiv.Perm (Fin m)}
    (h : m - TauCeti.orbitCount σ = 1) : σ.IsSwap := by
  have hdiff : σ.cycleType.sum - σ.cycleType.card = 1 := (cycleType_diff_eq σ).trans h
  have h2 := two_mul_card_le_sum_cycleType σ
  have hcard_pos : 0 < σ.cycleType.card := by
    by_contra h0; rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)] at hdiff; simp at hdiff
  obtain ⟨k, hk⟩ := Multiset.card_eq_one.mp (by omega : σ.cycleType.card = 1)
  rw [hk, Multiset.sum_singleton, Multiset.card_singleton] at hdiff
  exact Equiv.Perm.isSwap_iff_cycleType.mpr (by rw [hk, show k = 2 by omega])

private theorem cycle_card_cast_eq_zero_of_ones_mem {σ : Equiv.Perm (Fin m)} {v : Fin m → K}
    (hv : permActionEquiv K m σ v - v = fun _ ↦ (1 : K)) :
    (∀ i : Fin m, σ i ≠ i) ∧ ∀ c ∈ σ.cycleFactorsFinset, (c.supportFinset.card : K) = 0 := by
  refine ⟨fun i hi ↦ ?_, fun c hc ↦ ?_⟩
  · have hvi := congrFun hv i
    simp only [Pi.sub_apply, permActionEquiv_apply, (Equiv.symm_apply_eq σ).mpr hi.symm,
      sub_self] at hvi; exact one_ne_zero hvi.symm
  · have hact := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
    have hbij : ∑ i ∈ c.supportFinset, v (σ.symm i) = ∑ i ∈ c.supportFinset, v i :=
      Finset.sum_bij (fun i _ ↦ σ.symm i)
        (fun i hi ↦ by
          have hci : c.symm i ∈ c.supportFinset := mem_supportFinset_iff.mpr fun h0 ↦
            mem_supportFinset_iff.mp hi (by simpa using congrArg c h0)
          rwa [show σ.symm i = c.symm i from σ.injective
            (by rw [Equiv.apply_symm_apply, ← hact (c.symm i) hci, Equiv.apply_symm_apply])])
        (fun _ _ _ _ h ↦ σ.symm.injective h)
        (fun j hj ↦ ⟨σ j, by rw [← hact j hj]; exact apply_mem_supportFinset.mpr hj, by simp⟩)
        (fun _ _ ↦ rfl)
    have hsum1 : ∑ i ∈ c.supportFinset, (1 : K) = ∑ i ∈ c.supportFinset, (v (σ.symm i) - v i) :=
      Finset.sum_congr rfl fun i _ ↦ (congrFun hv i).symm
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_sub_distrib, hbij, sub_self] at hsum1
    exact hsum1

private theorem two_le_finrank_range_triple_swap (h2K : (2 : K) = 0) {a b c d e f : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    2 ≤ Module.finrank K (LinearMap.range
      ((fullyDeletedAction K 6 (Equiv.swap a b * (Equiv.swap c d * Equiv.swap e f))).toLinearMap -
        LinearMap.id)) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.swap a b * (Equiv.swap c d * Equiv.swap e f)
  let T : FullyDeletedModule K 6 →ₗ[K] FullyDeletedModule K 6 :=
    (fullyDeletedAction K 6 σ).toLinearMap - LinearMap.id
  have hσa : σ a = b := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne hae haf, Equiv.swap_apply_of_ne_of_ne hac had,
      Equiv.swap_apply_left]
  have hσc : σ c = d := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne hce hcf, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
  have hσe : σ e = f := by
    simp [σ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hcf.symm hdf.symm,
      Equiv.swap_apply_of_ne_of_ne haf.symm hbf.symm]
  let w₁ := T (toFullyDeleted K 6 (rootVec K 6 a c))
  let w₂ := T (toFullyDeleted K 6 (rootVec K 6 a e))
  have hli : LinearIndependent K ![w₁, w₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hw1 : w₁ = toFullyDeleted K 6 (rootVec K 6 b d - rootVec K 6 a c) := by
      change fullyDeletedAction K 6 σ _ - toFullyDeleted K 6 (rootVec K 6 a c) = _
      rw [fullyDeletedAction_rootVec, hσa, hσc, map_sub]
    have hw2 : w₂ = toFullyDeleted K 6 (rootVec K 6 b f - rootVec K 6 a e) := by
      change fullyDeletedAction K 6 σ _ - toFullyDeleted K 6 (rootVec K 6 a e) = _
      rw [fullyDeletedAction_rootVec, hσa, hσe, map_sub]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hw1, hw2, ← map_smul, ← map_add, toFullyDeleted_eq_zero_iff] at hg
    obtain ⟨r, hr⟩ := (mem_diagSubmodule_iff K 6).mp hg
    have hneg : ∀ x : K, -x = x := fun x ↦ by
      rw [neg_eq_iff_add_eq_zero, ← two_mul, h2K, zero_mul]
    have hrc : g 0 = r := by
      have h0 := hr c
      simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub, rootVec_coe,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
        hbc.symm, hcd, hac.symm, hcf, hce, sub_self, zero_sub, mul_one, mul_zero, add_zero,
        hneg] at h0; exact h0
    have hre : g 1 = r := by
      have h0 := hr e
      simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub, rootVec_coe,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
        hbe.symm, hde.symm, hae.symm, hce.symm, hef, sub_self, zero_sub, mul_one, mul_zero,
        zero_add, hneg] at h0; exact h0
    have hra : r = 0 := by
      have h0 := hr a
      simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub, rootVec_coe,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
        hab, had, hac, haf, hae, sub_self, sub_zero, zero_sub, mul_one, hneg, hrc, hre] at h0
      exact h0.symm.trans (by rw [← two_mul, h2K, zero_mul])
    intro i; fin_cases i
    · exact hrc.trans hra
    · exact hre.trans hra
  exact two_le_finrank_range_of_mem_linearIndependent ⟨_, rfl⟩ ⟨_, rfl⟩ hli

private theorem two_le_finrank_range_sub_id_of_sub_orbitCount_eq_three (hm : 5 ≤ m)
    {σ : Equiv.Perm (Fin m)} (h : m - TauCeti.orbitCount σ = 3) :
    2 ≤ Module.finrank K
      (LinearMap.range ((fullyDeletedAction K m σ).toLinearMap - LinearMap.id)) := by
  by_contra hlt
  let T_P : (Fin m → K) →ₗ[K] (Fin m → K) := (permActionEquiv K m σ).toLinearMap - LinearMap.id
  let T_V : FullyDeletedModule K m →ₗ[K] FullyDeletedModule K m :=
    (fullyDeletedAction K m σ).toLinearMap - LinearMap.id
  let q := (toFullyDeleted K m).comp (Submodule.inclusion (range_permSubId_le_zeroSum (K := K) σ))
  have hdim_TP : Module.finrank K (LinearMap.range T_P) = 3 := by
    rw [finrank_range_sub_id_permActionEquiv, h]
  have hq_le : Module.finrank K (LinearMap.range q) ≤ Module.finrank K (LinearMap.range T_V) + 1 :=
    finrank_range_quot_permSubId_le (K := K) σ
  have h1_mem : (fun _ : Fin m ↦ (1 : K)) ∈ LinearMap.range T_P := by
    by_contra hnot
    have hker_bot : LinearMap.ker q = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro w hw
      obtain ⟨c, hc⟩ := (mem_diagSubmodule_iff K m).mp ((toFullyDeleted_eq_zero_iff K m _).mp hw)
      have hc' : ∀ i : Fin m, w.val i = c := hc
      by_cases hc0 : c = 0
      · apply Subtype.ext; ext i; rw [hc' i, hc0]; rfl
      · exfalso; apply hnot
        have hmem := Submodule.smul_mem (LinearMap.range T_P) c⁻¹ w.property
        have heq : c⁻¹ • w.val = fun _ : Fin m ↦ (1 : K) :=
          funext fun i ↦ by simp [hc' i, inv_mul_cancel₀ hc0]
        rwa [heq] at hmem
    have hdim_q : Module.finrank K (LinearMap.range q) = Module.finrank K (LinearMap.range T_P) :=
      LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker_bot)
    rw [hdim_TP] at hdim_q; change ¬ 2 ≤ Module.finrank K (LinearMap.range T_V) at hlt; omega
  obtain ⟨v, hv⟩ := h1_mem
  obtain ⟨hnofix, hcyc_zero⟩ :=
    cycle_card_cast_eq_zero_of_ones_mem (hv : permActionEquiv _ _ _ _ - _ = _)
  have hsupp_univ : σ.supportFinset = Finset.univ := by ext i; simp [hnofix i]
  have hsum_m : σ.cycleType.sum = m := by
    rw [Equiv.Perm.sum_cycleType, hsupp_univ, Finset.card_univ, Fintype.card_fin]
  have hdiff : σ.cycleType.sum - σ.cycleType.card = 3 := (cycleType_diff_eq σ).trans h
  have h2m := two_mul_card_le_sum_cycleType σ
  rcases (by omega : m = 5 ∨ m = 6) with rfl | rfl
  · have hcf2 : σ.cycleFactorsFinset.card = 2 := by
      have hcard_ct : σ.cycleType.card = 2 := by omega
      have hmap := congrArg Multiset.card (Equiv.Perm.cycleType_def σ)
      rw [hcard_ct, Multiset.card_map] at hmap; exact hmap.symm
    obtain ⟨c₁, c₂, hne, hcf⟩ := Finset.card_eq_two.mp hcf2
    have hc1m : c₁ ∈ σ.cycleFactorsFinset := by rw [hcf]; simp
    have hc2m : c₂ ∈ σ.cycleFactorsFinset := by rw [hcf]; simp
    have hc10 : (c₁.supportFinset.card : K) = 0 := hcyc_zero c₁ hc1m
    have hc20 : (c₂.supportFinset.card : K) = 0 := hcyc_zero c₂ hc2m
    have hdisj := σ.cycleFactorsFinset_pairwise_disjoint hc1m hc2m hne
    have hsum5 : c₁.supportFinset.card + c₂.supportFinset.card = 5 := by
      rw [← hdisj.card_supportFinset_mul, prod_of_cycleFactorsFinset_eq_pair hne hcf, hsupp_univ,
        Finset.card_univ, Fintype.card_fin]
    have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc1m).1.two_le_card_supportFinset
    have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc2m).1.two_le_card_supportFinset
    have h23 : (2 : K) = 0 ∧ (3 : K) = 0 := by
      rcases (by omega : (c₁.supportFinset.card = 2 ∧ c₂.supportFinset.card = 3) ∨
          (c₁.supportFinset.card = 3 ∧ c₂.supportFinset.card = 2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by simpa [h1] using hc10, by simpa [h2] using hc20⟩
      · exact ⟨by simpa [h2] using hc20, by simpa [h1] using hc10⟩
    exact one_ne_zero (by rw [show (1 : K) = 3 - 2 by norm_num, h23.1, h23.2, sub_self])
  · have hcf3 : σ.cycleFactorsFinset.card = 3 := by
      have hcard_ct : σ.cycleType.card = 3 := by omega
      have hmap := congrArg Multiset.card (Equiv.Perm.cycleType_def σ)
      rw [hcard_ct, Multiset.card_map] at hmap; exact hmap.symm
    obtain ⟨c₁, c₂, c₃, h12, h13, h23, hcf⟩ := Finset.card_eq_three.mp hcf3
    have hc1m : c₁ ∈ σ.cycleFactorsFinset := by rw [hcf]; simp
    have hc2m : c₂ ∈ σ.cycleFactorsFinset := by rw [hcf]; simp
    have hc3m : c₃ ∈ σ.cycleFactorsFinset := by rw [hcf]; simp
    have hd12 := σ.cycleFactorsFinset_pairwise_disjoint hc1m hc2m h12
    have hd13 := σ.cycleFactorsFinset_pairwise_disjoint hc1m hc3m h13
    have hd23 := σ.cycleFactorsFinset_pairwise_disjoint hc2m hc3m h23
    have hprod : c₁ * (c₂ * c₃) = σ := prod_of_cycleFactorsFinset_eq_triple h12 h13 h23 hcf
    have hsum6 : c₁.supportFinset.card + c₂.supportFinset.card + c₃.supportFinset.card = 6 := by
      have := (hd12.mul_right hd13).card_supportFinset_mul
      rw [hd23.card_supportFinset_mul, hprod, hsupp_univ, Finset.card_univ,
        Fintype.card_fin] at this
      omega
    have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc1m).1.two_le_card_supportFinset
    have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc2m).1.two_le_card_supportFinset
    have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc3m).1.two_le_card_supportFinset
    have hlen1 : c₁.supportFinset.card = 2 := by omega
    have h2K : (2 : K) = 0 := by simpa [hlen1] using hcyc_zero c₁ hc1m
    obtain ⟨a, b, hab, rfl⟩ := card_supportFinset_eq_two.mp hlen1
    obtain ⟨c, d, hcd, rfl⟩ := card_supportFinset_eq_two.mp (by omega : c₂.supportFinset.card = 2)
    obtain ⟨e, f, hef, rfl⟩ := card_supportFinset_eq_two.mp (by omega : c₃.supportFinset.card = 2)
    have h12' : _root_.Disjoint (Equiv.swap a b).supportFinset (Equiv.swap c d).supportFinset :=
      disjoint_iff_disjoint_supportFinset.mp hd12
    have h13' : _root_.Disjoint (Equiv.swap a b).supportFinset (Equiv.swap e f).supportFinset :=
      disjoint_iff_disjoint_supportFinset.mp hd13
    have h23' : _root_.Disjoint (Equiv.swap c d).supportFinset (Equiv.swap e f).supportFinset :=
      disjoint_iff_disjoint_supportFinset.mp hd23
    rw [supportFinset_swap hab, supportFinset_swap hcd] at h12'
    rw [supportFinset_swap hab, supportFinset_swap hef] at h13'
    rw [supportFinset_swap hcd, supportFinset_swap hef] at h23'
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
      Finset.mem_singleton, not_or] at h12' h13' h23'
    rw [← hprod] at hlt
    exact hlt (two_le_finrank_range_triple_swap h2K hab h12'.1.1 h12'.1.2 h13'.1.1 h13'.1.2
      h12'.2.1 h12'.2.2 h13'.2.1 h13'.2.2 hcd h23'.1.1 h23'.1.2 h23'.2.1 h23'.2.2 hef)

/-- **Exact characterization of rank-$1$ residuals on $V_m(K)$**: for $5 \le m$ and any field $K$,
$\mathrm{rank}(\rho(\sigma) - \mathrm{id}) = 1$ on $V_m(K)$ if and only if $\sigma$ is a
transposition. -/
theorem finrank_range_sub_id_fullyDeletedAction_eq_one_iff (hm : 5 ≤ m)
    {σ : Equiv.Perm (Fin m)} :
    Module.finrank K
      (LinearMap.range ((fullyDeletedAction K m σ).toLinearMap - LinearMap.id)) = 1 ↔
        σ.IsSwap := by
  refine ⟨fun hr1 ↦ ?_, fun ⟨a, b, hab, h⟩ ↦ h ▸
    finrank_range_sub_id_fullyDeletedAction_swap (by omega) hab⟩
  have hbound := finrank_range_sub_id_perm_le_add_two (K := K) σ
  rw [hr1, finrank_range_sub_id_permActionEquiv] at hbound
  rcases (by omega : m - TauCeti.orbitCount σ = 0 ∨ m - TauCeti.orbitCount σ = 1 ∨
      m - TauCeti.orbitCount σ = 2 ∨ m - TauCeti.orbitCount σ = 3) with h0 | h1 | h2 | h3
  · exfalso; have hle := finrank_range_sub_id_fullyDeletedAction_le (K := K) σ
    rw [hr1, finrank_range_sub_id_permActionEquiv, h0] at hle; omega
  · exact isSwap_of_sub_orbitCount_eq_one h1
  · exfalso
    rcases isThreeCycle_or_double_swap_of_sub_orbitCount_eq_two h2 with h3c |
        ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
    · rw [finrank_range_sub_id_fullyDeletedAction_of_isThreeCycle hm h3c] at hr1; omega
    · rw [finrank_range_sub_id_fullyDeletedAction_double_swap hm hab hac had hbc hbd hcd] at hr1
      omega
  · exfalso; have := two_le_finrank_range_sub_id_of_sub_orbitCount_eq_three (K := K) hm h3; omega

/-- For $5 \le m$ and any field $K$, no element of $\mathfrak{A}_m$ has residual rank $1$ on
$V_m(K)$; in particular, $\mathfrak{A}_m$ contains no transvections or pseudo-reflections. -/
theorem finrank_range_sub_id_fullyDeletedAction_ne_one_of_mem_alternatingGroup (hm : 5 ≤ m)
    {σ : Equiv.Perm (Fin m)} (hσ : σ ∈ alternatingGroup (Fin m)) :
    Module.finrank K
      (LinearMap.range ((fullyDeletedAction K m σ).toLinearMap - LinearMap.id)) ≠ 1 := by
  intro hr1
  have hsign1 : Equiv.Perm.sign σ = 1 := hσ
  have hsign_neg := ((finrank_range_sub_id_fullyDeletedAction_eq_one_iff hm).mp hr1).sign_eq
  rw [hsign1] at hsign_neg; exact absurd hsign_neg (by decide)

end ResidualRank

section Irreducibility

variable {K : Type*} [Field K] {m : ℕ}

private theorem rootVec_span_eq_top (hm : 1 ≤ m) :
    Submodule.span K {x : FullyDeletedModule K m |
      ∃ a b : Fin m, x = toFullyDeleted K m (rootVec K m a b)} = ⊤ := by
  rw [eq_top_iff]; intro x _; obtain ⟨u, rfl⟩ := toFullyDeleted_surjective K m x
  let i₀ : Fin m := ⟨0, hm⟩
  have hu : u = ∑ i : Fin m, u.val i • rootVec K m i i₀ := by
    apply Subtype.ext; ext j
    simp only [Submodule.coe_sum, Submodule.coe_smul, rootVec_coe, Finset.sum_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply, mul_sub]
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin m, u.val i * (if j = i then (1 : K) else 0) = u.val j := by simp
    have h2 : ∑ i : Fin m, u.val i * (if j = i₀ then (1 : K) else 0) = 0 := by
      rw [← Finset.sum_mul, (mem_zeroSumSubmodule_iff K m).mp u.property, zero_mul]
    rw [h1, h2, sub_zero]
  rw [hu, map_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, i₀, rfl⟩)

private theorem exists_ne_pair_of_ne_zero (hm : 1 ≤ m) {u : zeroSumSubmodule K m}
    (hx0 : toFullyDeleted K m u ≠ 0) : ∃ a b : Fin m, u.val a ≠ u.val b ∧ a ≠ b := by
  have hex : ∃ a b : Fin m, u.val a ≠ u.val b := by
    by_contra! hall
    exact hx0 ((toFullyDeleted_eq_zero_iff K m u).mpr
      ((mem_diagSubmodule_iff K m).mpr ⟨u.val ⟨0, hm⟩, fun i ↦ hall i ⟨0, hm⟩⟩))
  obtain ⟨a, b, hab_val⟩ := hex
  exact ⟨a, b, hab_val, fun h ↦ hab_val (h ▸ rfl)⟩

private theorem exists_apply_pair_of_ne {a b c d : Fin m} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ τ : Equiv.Perm (Fin m), τ a = c ∧ τ b = d := by
  let τ₀ : Equiv.Perm (Fin m) := Equiv.swap a c
  refine ⟨Equiv.swap (τ₀ b) d * τ₀, ?_, by simp⟩
  have h1 : τ₀ a = c := Equiv.swap_apply_left a c
  have h2 : τ₀ b ≠ c := fun h ↦ hab (τ₀.injective (h.trans h1.symm).symm)
  simp [h1, Equiv.swap_apply_of_ne_of_ne h2.symm hcd]

private theorem eq_top_of_rootVec_mem_of_alternating (hm : 4 ≤ m)
    {W : Submodule K (FullyDeletedModule K m)}
    (hinv : ∀ σ ∈ alternatingGroup (Fin m), W.map (fullyDeletedAction K m σ).toLinearMap ≤ W)
    {a b : Fin m} (hab : a ≠ b) (hmem : toFullyDeleted K m (rootVec K m a b) ∈ W) : W = ⊤ := by
  have hall : ∀ c d : Fin m, toFullyDeleted K m (rootVec K m c d) ∈ W := by
    intro c d; rcases eq_or_ne c d with rfl | hcd
    · rw [show rootVec K m c c = 0 from Subtype.ext (sub_self _), map_zero]; exact W.zero_mem
    · obtain ⟨τ, hτa, hτb⟩ := exists_apply_pair_of_ne hab hcd
      have hex : ∃ σ ∈ alternatingGroup (Fin m), σ a = c ∧ σ b = d := by
        by_cases hsign : Equiv.Perm.sign τ = 1
        · exact ⟨τ, hsign, hτa, hτb⟩
        · have hcomp : 1 < (({c, d} : Finset (Fin m))ᶜ).card := by
            rw [Finset.card_compl, Fintype.card_fin]
            have := Finset.card_le_two (a := c) (b := d); omega
          obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcomp
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
          refine ⟨Equiv.swap x y * τ, ?_,
            by simp [hτa, Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.1) (Ne.symm hy.1)],
            by simp [hτb, Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.2) (Ne.symm hy.2)]⟩
          change Equiv.Perm.sign (Equiv.swap x y * τ) = 1
          rw [map_mul, Equiv.Perm.sign_swap hxy]
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | hm1
          · exact absurd h1 hsign
          · rw [hm1]; decide
      obtain ⟨σ, hσ, hσa, hσb⟩ := hex
      have hact : fullyDeletedAction K m σ (toFullyDeleted K m (rootVec K m a b)) ∈ W :=
        hinv σ hσ ⟨_, hmem, rfl⟩
      rwa [fullyDeletedAction_rootVec, hσa, hσb] at hact
  rw [eq_top_iff, ← rootVec_span_eq_top (K := K) (by omega), Submodule.span_le]
  rintro _ ⟨c, d, rfl⟩; exact hall c d

/-- **Irreducibility of $V_m(K)$ under $\mathfrak{S}_m$**: for any field $K$ and $3 \le m$,
the only $\mathfrak{S}_m$-invariant subspaces of $V_m(K)$ are $\bot$ and $\top$. -/
theorem eq_bot_or_top_of_invariant_fullyDeletedAction (hm : 3 ≤ m)
    (W : Submodule K (FullyDeletedModule K m))
    (hinv : ∀ σ : Equiv.Perm (Fin m), W.map (fullyDeletedAction K m σ).toLinearMap ≤ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right; obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨u, rfl⟩ := toFullyDeleted_surjective K m x
    obtain ⟨a, b, hab_val, hab⟩ := exists_ne_pair_of_ne_zero (by omega) hx0
    have hsub : toFullyDeleted K m u -
        fullyDeletedAction K m (Equiv.swap a b) (toFullyDeleted K m u) ∈ W :=
      W.sub_mem hxW (hinv (Equiv.swap a b) ⟨_, hxW, rfl⟩)
    rw [fullyDeletedAction_swap_apply, sub_sub_cancel, fullyDeletedForm_rootVec_mk] at hsub
    have hroot : toFullyDeleted K m (rootVec K m a b) ∈ W := by
      have hsmul := W.smul_mem (u.val a - u.val b)⁻¹ hsub
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab_val), one_smul] at hsmul
    have hall : ∀ c d : Fin m, toFullyDeleted K m (rootVec K m c d) ∈ W := by
      intro c d; rcases eq_or_ne c d with rfl | hcd
      · rw [show rootVec K m c c = 0 from Subtype.ext (sub_self _), map_zero]; exact W.zero_mem
      · obtain ⟨τ, hτa, hτb⟩ := exists_apply_pair_of_ne hab hcd
        have hact : fullyDeletedAction K m τ (toFullyDeleted K m (rootVec K m a b)) ∈ W :=
          hinv τ ⟨_, hroot, rfl⟩
        rwa [fullyDeletedAction_rootVec, hτa, hτb] at hact
    rw [eq_top_iff, ← rootVec_span_eq_top (K := K) (by omega), Submodule.span_le]
    rintro _ ⟨c, d, rfl⟩; exact hall c d

private theorem permSub_mem_of_invariant {W : Submodule K (FullyDeletedModule K m)}
    {σ : Equiv.Perm (Fin m)} (hσ : W.map (fullyDeletedAction K m σ).toLinearMap ≤ W)
    {u : zeroSumSubmodule K m} (hu : toFullyDeleted K m u ∈ W) :
    toFullyDeleted K m ⟨permActionEquiv K m σ u.val - u.val,
      (zeroSumSubmodule K m).sub_mem
        (permActionEquiv_mem_zeroSumSubmodule K m σ u.property) u.property⟩ ∈ W := by
  have h1 := W.sub_mem (hσ ⟨_, hu, rfl⟩) hu
  rwa [LinearEquiv.coe_toLinearMap, fullyDeletedAction_mk, ← map_sub] at h1

/-- **Irreducibility of $V_m(K)$ under $\mathfrak{A}_m$**: for any field $K$ and $5 \le m$,
the only $\mathfrak{A}_m$-invariant subspaces of $V_m(K)$ are $\bot$ and $\top$. -/
theorem eq_bot_or_top_of_invariant_fullyDeletedAction_alternating (hm : 5 ≤ m)
    (W : Submodule K (FullyDeletedModule K m))
    (hinv : ∀ σ ∈ alternatingGroup (Fin m), W.map (fullyDeletedAction K m σ).toLinearMap ≤ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right; obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨u, rfl⟩ := toFullyDeleted_surjective K m x
    obtain ⟨a, b, hab_val, hab⟩ := exists_ne_pair_of_ne_zero (by omega) hx0
    obtain ⟨c, hca, hcb⟩ := exists_notMem_pair (by omega : 3 ≤ m) a b
    obtain ⟨d, hda, hdb, hdc, _⟩ := exists_notMem_quad hm a b c a
    obtain ⟨e, hea, heb, hec, hed⟩ := exists_notMem_quad hm a b c d
    have hac : a ≠ c := Ne.symm hca; have hbc : b ≠ c := Ne.symm hcb
    have had : a ≠ d := Ne.symm hda; have hbd : b ≠ d := Ne.symm hdb
    have hcd : c ≠ d := Ne.symm hdc; have hae : a ≠ e := Ne.symm hea
    have hce : c ≠ e := Ne.symm hec
    let τ₁ : Equiv.Perm (Fin m) := Equiv.swap a b * Equiv.swap c d
    let τ₂ : Equiv.Perm (Fin m) := Equiv.swap a e * Equiv.swap a b
    let τ₃ : Equiv.Perm (Fin m) := Equiv.swap a e * Equiv.swap a c
    have hτ₁ := Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨a, b, hab, rfl⟩ ⟨c, d, hcd, rfl⟩
    have hτ₂ := Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨a, e, hae, rfl⟩ ⟨a, b, hab, rfl⟩
    have hτ₃ := Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨a, e, hae, rfl⟩ ⟨a, c, hac, rfl⟩
    let v : zeroSumSubmodule K m := ⟨permActionEquiv K m τ₁ u.val - u.val,
      (zeroSumSubmodule K m).sub_mem
        (permActionEquiv_mem_zeroSumSubmodule K m τ₁ u.property) u.property⟩
    let w : zeroSumSubmodule K m := ⟨permActionEquiv K m τ₂ v.val - v.val,
      (zeroSumSubmodule K m).sub_mem
        (permActionEquiv_mem_zeroSumSubmodule K m τ₂ v.property) v.property⟩
    let z : zeroSumSubmodule K m := ⟨permActionEquiv K m τ₃ w.val - w.val,
      (zeroSumSubmodule K m).sub_mem
        (permActionEquiv_mem_zeroSumSubmodule K m τ₃ w.property) w.property⟩
    have hzW : toFullyDeleted K m z ∈ W := permSub_mem_of_invariant (hinv τ₃ hτ₃)
      (permSub_mem_of_invariant (hinv τ₂ hτ₂) (permSub_mem_of_invariant (hinv τ₁ hτ₁) hxW))
    have hz_eq : z = (u.val a - u.val b) • rootVec K m c e := by
      have hτ₁s : ∀ i : Fin m, τ₁.symm i = Equiv.swap c d (Equiv.swap a b i) := fun _ ↦ rfl
      have hτ₂s : ∀ i : Fin m, τ₂.symm i = Equiv.swap a b (Equiv.swap a e i) := fun _ ↦ rfl
      have hτ₃s : ∀ i : Fin m, τ₃.symm i = Equiv.swap a c (Equiv.swap a e i) := fun _ ↦ rfl
      have hva : v.val a = u.val b - u.val a := by
        simp [v, permActionEquiv_apply, hτ₁s, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hbc hbd]
      have hvb : v.val b = u.val a - u.val b := by
        simp [v, permActionEquiv_apply, hτ₁s, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hac had]
      have hve : v.val e = 0 := by
        simp [v, permActionEquiv_apply, hτ₁s, Equiv.swap_apply_of_ne_of_ne hea heb,
          Equiv.swap_apply_of_ne_of_ne hec hed]
      have hwa : w.val a = u.val a - u.val b := by
        have h2a : τ₂.symm a = e := by
          simp [hτ₂s, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hea heb]
        simp [w, permActionEquiv_apply, h2a, hve, hva]
      have hwe : w.val e = u.val a - u.val b := by
        have h2e : τ₂.symm e = b := by simp [hτ₂s, Equiv.swap_apply_right, Equiv.swap_apply_left]
        simp [w, permActionEquiv_apply, h2e, hvb, hve]
      have hwc : w.val c = 0 := by
        have h2c : τ₂.symm c = c := by
          simp [hτ₂s, Equiv.swap_apply_of_ne_of_ne hca hce, Equiv.swap_apply_of_ne_of_ne hca hcb]
        simp [w, permActionEquiv_apply, h2c]
      have h3a : τ₃.symm a = e := by
        rw [hτ₃s, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hea hec]
      have h3e : τ₃.symm e = c := by rw [hτ₃s, Equiv.swap_apply_right, Equiv.swap_apply_left]
      have h3c : τ₃.symm c = a := by
        rw [hτ₃s, Equiv.swap_apply_of_ne_of_ne hca hce, Equiv.swap_apply_right]
      apply Subtype.ext; ext i
      simp only [Submodule.coe_smul, rootVec_coe, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Pi.single_apply, mul_sub, mul_ite, mul_one, mul_zero]
      by_cases hia : i = a
      · rw [hia]; simp [z, permActionEquiv_apply, h3a, hwe, hwa, hac, hae]
      · by_cases hie : i = e
        · rw [hie]; simp [z, permActionEquiv_apply, h3e, hwc, hwe, hec]
        · by_cases hic : i = c
          · rw [hic]; simp [z, permActionEquiv_apply, h3c, hwa, hwc, hce]
          · have h3i : τ₃.symm i = i := by
              simp [hτ₃s, Equiv.swap_apply_of_ne_of_ne hia hie,
                Equiv.swap_apply_of_ne_of_ne hia hic]
            simp [z, permActionEquiv_apply, h3i, hic, hie]
    have hroot : toFullyDeleted K m (rootVec K m c e) ∈ W := by
      rw [hz_eq, map_smul] at hzW
      have hsmul := W.smul_mem (u.val a - u.val b)⁻¹ hzW
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab_val), one_smul] at hsmul
    exact eq_top_of_rootVec_mem_of_alternating (by omega) hinv hce hroot

end Irreducibility

section Witnesses

/-- At $m = 4$ over $\mathbb{F}_2$, $\dim_{\mathbb{F}_2} V_4(\mathbb{F}_2) = 2$. -/
theorem finrank_fullyDeletedModule_zmod2_four :
    Module.finrank (ZMod 2) (FullyDeletedModule (ZMod 2) 4) = 2 :=
  finrank_fullyDeletedModule_of_even (K := ZMod 2) (m := 4) ⟨2, rfl⟩ (by omega)

/-- Sharpness witness: at $m = 4$ over $\mathbb{F}_2$, $(0\,1)(2\,3)$ lies in the kernel of
`fullyDeletedAction (ZMod 2) 4`. -/
theorem double_swap_mem_ker_fullyDeletedAction_zmod2_four :
    Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3 ∈
      (fullyDeletedAction (ZMod 2) 4).ker := by
  rw [MonoidHom.mem_ker]; apply LinearEquiv.ext; intro x
  obtain ⟨u, rfl⟩ := toFullyDeleted_surjective (ZMod 2) 4 x
  change fullyDeletedAction (ZMod 2) 4 (Equiv.swap 0 1 * Equiv.swap 2 3)
      (toFullyDeleted (ZMod 2) 4 u) = toFullyDeleted (ZMod 2) 4 u
  rw [fullyDeletedAction_mk, ← sub_eq_zero, ← map_sub, toFullyDeleted_eq_zero_iff,
    mem_diagSubmodule_iff]
  have hsum : (u.val 0 + u.val 1) + (u.val 2 + u.val 3) = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using (mem_zeroSumSubmodule_iff (ZMod 2) 4).mp u.property
  have h2 : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
  have hneg : ∀ a : ZMod 2, -a = a := CharTwo.neg_eq
  have h0123 : u.val 2 + u.val 3 = u.val 0 + u.val 1 := by
    have h2' := congrArg (· + (u.val 0 + u.val 1)) hsum
    simp only [zero_add] at h2'
    rwa [add_comm (u.val 0 + u.val 1) (u.val 2 + u.val 3), add_assoc, h2, add_zero] at h2'
  refine ⟨u.val 0 + u.val 1, fun i ↦ ?_⟩; fin_cases i
  · change u.val 1 - u.val 0 = u.val 0 + u.val 1; rw [sub_eq_add_neg, hneg, add_comm]
  · change u.val 0 - u.val 1 = u.val 0 + u.val 1; rw [sub_eq_add_neg, hneg]
  · change u.val 3 - u.val 2 = u.val 0 + u.val 1; rw [sub_eq_add_neg, hneg, add_comm, h0123]
  · change u.val 2 - u.val 3 = u.val 0 + u.val 1; rw [sub_eq_add_neg, hneg, h0123]

/-- At $m = 5$ over $\mathbb{F}_2$, $\dim_{\mathbb{F}_2} V_5(\mathbb{F}_2) = 4$. -/
theorem finrank_fullyDeletedModule_zmod2_five :
    Module.finrank (ZMod 2) (FullyDeletedModule (ZMod 2) 5) = 4 :=
  finrank_fullyDeletedModule_of_odd (K := ZMod 2) (m := 5) ⟨2, rfl⟩

/-- At $m = 5$ over $\mathbb{F}_2$, `fullyDeletedAction (ZMod 2) 5` is faithful. -/
theorem ker_fullyDeletedAction_zmod2_five :
    (fullyDeletedAction (ZMod 2) 5).ker = ⊥ :=
  ker_fullyDeletedAction_eq_bot (K := ZMod 2) (m := 5) (by omega)

/-- At $m = 5$ over $\mathbb{F}_2$, $(0\,1)$ has residual rank $1$. -/
theorem finrank_range_sub_id_swap_zmod2_five :
    Module.finrank (ZMod 2) (LinearMap.range
      ((fullyDeletedAction (ZMod 2) 5 (Equiv.swap 0 1)).toLinearMap - LinearMap.id)) = 1 :=
  finrank_range_sub_id_fullyDeletedAction_swap (K := ZMod 2) (m := 5) (by omega) (by decide)

/-- At $m = 5$ over $\mathbb{F}_2$, $(0\,1)(2\,3)$ has residual rank $2$. -/
theorem finrank_range_sub_id_double_swap_zmod2_five :
    Module.finrank (ZMod 2) (LinearMap.range
      ((fullyDeletedAction (ZMod 2) 5 (Equiv.swap 0 1 * Equiv.swap 2 3)).toLinearMap -
        LinearMap.id)) = 2 :=
  finrank_range_sub_id_fullyDeletedAction_double_swap (K := ZMod 2) (m := 5) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Witnesses

end Equiv.Perm

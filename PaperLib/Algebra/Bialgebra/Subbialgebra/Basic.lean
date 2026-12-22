module

public import Mathlib.RingTheory.Bialgebra.Equiv
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Lattice
public import TauCeti.LinearAlgebra.TensorProduct.Basic

import TauCeti.Algebra.Coalgebra.Subcoalgebra.Map
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Tensor Intersections of Subspaces and Subbialgebras over Commutative Semirings

This module proves the two-index and diagonal intersection formulas for tensor products of
subspaces over a field, completes the complete-lattice structure on `TauCeti.Subcoalgebra` over a
field, and introduces unbundled (`Subalgebra.IsSubbialgebra`) and bundled (`TauCeti.Subbialgebra`)
subbialgebras over a commutative semiring, together with Porst's subalgebra-generation theorem,
join-semilattice and `SupSet` structures, and functoriality along bialgebra morphisms and
equivalences.

## Main declarations

- `Submodule.iInf_iInf_map₂_mk_of_antitone`, `Submodule.mem_range_mapIncl_iff_forall_dual`,
  `Submodule.range_mapIncl_iInf_iInf`, `Submodule.map₂_mk_iInf`, `Submodule.iInf_range_mapIncl`,
  `Submodule.map₂_mk_iInf_same`, `Submodule.map₂_mk_iInf_nat`,
  `TauCeti.Subcoalgebra.instCompleteLattice`: antitone double-infimum collapse over a commutative
  semiring, dual-functional characterization and arbitrary two-index and diagonal intersection
  identities for subspace tensor products over a field, and the complete lattice of subcoalgebras.
- `Subalgebra.IsSubbialgebra`, `Subalgebra.IsSubbialgebra.adjoin_of_subset`,
  `Subalgebra.IsSubbialgebra.adjoin_subcoalgebra`, `TauCeti.Subbialgebra`,
  `TauCeti.Subbialgebra.toSubcoalgebra`, `TauCeti.Subbialgebra.adjoin`,
  `TauCeti.Subbialgebra.map`, `TauCeti.Subbialgebra.mapEquiv`, `BialgHom.rangeBialg`: unbundled and
  bundled subbialgebras over a commutative semiring, Porst's generation theorem, join semilattice
  and `SupSet` structures, and functoriality along bialgebra morphisms and equivalences.
-/

public section

/-! ### Two-index and diagonal tensor intersections of subspaces -/

section SubspaceTensorIntersections

open scoped TensorProduct

universe u v w

/-- Over any commutative semiring `R`, the bilinear span `Submodule.map₂ (TensorProduct.mk R M N)`
of indexed infima is contained in the two-index infimum of bilinear spans. -/
theorem Submodule.map₂_mk_iInf_le {R : Type u} [CommSemiring R]
    {M : Type v} {N : Type w} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {ι₁ ι₂ : Sort*} (V : ι₁ → Submodule R M) (W : ι₂ → Submodule R N) :
    Submodule.map₂ (TensorProduct.mk R M N) (⨅ i, V i) (⨅ j, W j) ≤
      ⨅ (i) (j), Submodule.map₂ (TensorProduct.mk R M N) (V i) (W j) :=
  le_iInf₂ fun i j ↦ Submodule.map₂_le_map₂ (iInf_le V i) (iInf_le W j)

/-- Over any commutative semiring `R` and join-semilattice `ι`, the double infimum
`⨅ i, ⨅ j, V i ⊗_R W j` of antitone submodule families collapses to `⨅ i, V i ⊗_R W i`. -/
theorem Submodule.iInf_iInf_map₂_mk_of_antitone {R : Type u} [CommSemiring R]
    {M : Type v} {N : Type w} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {ι : Type*} [SemilatticeSup ι] {V : ι → Submodule R M} {W : ι → Submodule R N}
    (hV : Antitone V) (hW : Antitone W) :
    (⨅ (i) (j), Submodule.map₂ (TensorProduct.mk R M N) (V i) (W j)) =
      ⨅ i, Submodule.map₂ (TensorProduct.mk R M N) (V i) (W i) := by
  refine le_antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · simp only [Submodule.mem_iInf] at hz ⊢; exact fun i ↦ hz i i
  · simp only [Submodule.mem_iInf] at hz ⊢
    exact fun i j ↦ Submodule.map₂_le_map₂ (hV le_sup_left) (hW le_sup_right) (hz (i ⊔ j))

/-- Dual-functional characterization of subspace tensor products over a field `K`: `z : M ⊗[K] N`
lies in `LinearMap.range (TensorProduct.mapIncl p q)` iff contracting with every `f : Dual K N` on
the right lands in `p` and contracting with every `g : Dual K M` on the left lands in `q`. -/
theorem Submodule.mem_range_mapIncl_iff_forall_dual {K : Type u} [Field K]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (p : Submodule K M) (q : Submodule K N) (z : M ⊗[K] N) :
    z ∈ LinearMap.range (TensorProduct.mapIncl p q) ↔
      (∀ f : Module.Dual K N, LinearMap.tensorComponent f z ∈ p) ∧
        (∀ g : Module.Dual K M, LinearMap.tensorComponent g (TensorProduct.comm K M N z) ∈ q) := by
  constructor
  · rintro ⟨w, rfl⟩; refine ⟨fun f ↦ ?_, fun g ↦ ?_⟩
    · rw [TensorProduct.mapIncl, LinearMap.tensorComponent_map]
      exact (LinearMap.tensorComponent (f.comp q.subtype) w).property
    · rw [(TensorProduct.map_comm q.subtype p.subtype w).symm, LinearMap.tensorComponent_map]
      exact (LinearMap.tensorComponent (g.comp p.subtype) (TensorProduct.comm K p q w)).property
  · rintro ⟨hp, hq⟩
    obtain ⟨u, rfl⟩ := (Submodule.tensor_mem_range_iff_forall_tensorComponent_mem p z).mpr hp
    have hq_u : ∀ g : Module.Dual K p,
        LinearMap.tensorComponent g (TensorProduct.comm K p N u) ∈ q := fun g ↦ by
      have hg' : (Subspace.dualLift p g).comp p.subtype = g :=
        LinearMap.ext fun x ↦ Subspace.dualLift_of_subtype x
      have h1 := hq (Subspace.dualLift p g)
      rw [(TensorProduct.map_comm LinearMap.id p.subtype u).symm, LinearMap.tensorComponent_map,
        LinearMap.id_apply, hg'] at h1
      exact h1
    obtain ⟨v, hv⟩ := (Submodule.tensor_mem_range_iff_forall_tensorComponent_mem q
      (TensorProduct.comm K p N u)).mpr hq_u
    refine ⟨TensorProduct.comm K q p v, ?_⟩
    have hv' : TensorProduct.map LinearMap.id q.subtype (TensorProduct.comm K q p v) = u := by
      have h1 := congrArg (TensorProduct.comm K N p) hv
      rw [(TensorProduct.map_comm LinearMap.id q.subtype v).symm] at h1
      exact h1.trans ((TensorProduct.comm K p N).symm_apply_apply u)
    calc TensorProduct.mapIncl p q (TensorProduct.comm K q p v)
        = TensorProduct.map p.subtype LinearMap.id
            (TensorProduct.map LinearMap.id q.subtype (TensorProduct.comm K q p v)) := by
          rw [TensorProduct.mapIncl, TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
      _ = TensorProduct.map p.subtype LinearMap.id u := congrArg _ hv'

/-- Over a field `K`, for any nonempty families `V : ι₁ → Submodule K M` and
`W : ι₂ → Submodule K N`, the range of `mapIncl (⨅ i, V i) (⨅ j, W j)` equals the double infimum. -/
theorem Submodule.range_mapIncl_iInf_iInf {K : Type u} [Field K]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {ι₁ ι₂ : Sort*} [Nonempty ι₁] [Nonempty ι₂]
    (V : ι₁ → Submodule K M) (W : ι₂ → Submodule K N) :
    LinearMap.range (TensorProduct.mapIncl (⨅ i, V i) (⨅ j, W j)) =
      ⨅ (i) (j), LinearMap.range (TensorProduct.mapIncl (V i) (W j)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι₁›; obtain ⟨j₀⟩ := ‹Nonempty ι₂›; ext z
  simp only [Submodule.mem_iInf, Submodule.mem_range_mapIncl_iff_forall_dual]
  exact ⟨fun h i j ↦ ⟨fun f ↦ h.1 f i, fun g ↦ h.2 g j⟩,
    fun h ↦ ⟨fun f i ↦ (h i j₀).1 f, fun g j ↦ (h i₀ j).2 g⟩⟩

/-- Over a field `K`, for any nonempty families `V : ι₁ → Submodule K M` and
`W : ι₂ → Submodule K N`, `map₂ (mk K M N) (⨅ i, V i) (⨅ j, W j)` equals the double infimum. -/
theorem Submodule.map₂_mk_iInf {K : Type u} [Field K]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {ι₁ ι₂ : Sort*} [Nonempty ι₁] [Nonempty ι₂]
    (V : ι₁ → Submodule K M) (W : ι₂ → Submodule K N) :
    Submodule.map₂ (TensorProduct.mk K M N) (⨅ i, V i) (⨅ j, W j) =
      ⨅ (i) (j), Submodule.map₂ (TensorProduct.mk K M N) (V i) (W j) := by
  simp only [← TensorProduct.range_mapIncl, Submodule.range_mapIncl_iInf_iInf]

/-- Over a field `K`, for any (possibly empty) index sort `ι` and families
`V : ι → Submodule K M` and `W : ι → Submodule K N`, `mapIncl` commutes with diagonal infima. -/
theorem Submodule.iInf_range_mapIncl {K : Type u} [Field K]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {ι : Sort*} (V : ι → Submodule K M) (W : ι → Submodule K N) :
    LinearMap.range (TensorProduct.mapIncl (⨅ i, V i) (⨅ i, W i)) =
      ⨅ i, LinearMap.range (TensorProduct.mapIncl (V i) (W i)) := by
  ext z; simp only [Submodule.mem_iInf, Submodule.mem_range_mapIncl_iff_forall_dual]
  exact ⟨fun h i ↦ ⟨fun f ↦ h.1 f i, fun g ↦ h.2 g i⟩,
    fun h ↦ ⟨fun f i ↦ (h i).1 f, fun g i ↦ (h i).2 g⟩⟩

/-- Over a field `K`, for any (possibly empty) index sort `ι` and families
`V : ι → Submodule K M` and `W : ι → Submodule K N`, `map₂ (mk K M N)` commutes with `⨅`. -/
theorem Submodule.map₂_mk_iInf_same {K : Type u} [Field K]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {ι : Sort*} (V : ι → Submodule K M) (W : ι → Submodule K N) :
    Submodule.map₂ (TensorProduct.mk K M N) (⨅ i, V i) (⨅ i, W i) =
      ⨅ i, Submodule.map₂ (TensorProduct.mk K M N) (V i) (W i) := by
  simp only [← TensorProduct.range_mapIncl, Submodule.iInf_range_mapIncl]

/-- Over a field `K`, any sequence `V : ℕ → Submodule K M` satisfies
`map₂ (mk K M M) (⨅ n, V n) (⨅ n, V n) = ⨅ n, map₂ (mk K M M) (V n) (V n)`. -/
theorem Submodule.map₂_mk_iInf_nat {K : Type u} [Field K]
    {M : Type v} [AddCommGroup M] [Module K M] (V : ℕ → Submodule K M) :
    Submodule.map₂ (TensorProduct.mk K M M) (⨅ n, V n) (⨅ n, V n) =
      ⨅ n, Submodule.map₂ (TensorProduct.mk K M M) (V n) (V n) :=
  Submodule.map₂_mk_iInf_same V V

namespace TauCeti.Subcoalgebra

variable {K : Type u} [Field K] {C : Type v} [AddCommGroup C] [Module K C] [CoalgebraStruct K C]

/-- Binary intersection `D₁ ⊓ D₂` of subcoalgebras over a field `K`. -/
instance instMin : Min (Subcoalgebra K C) where
  min D₁ D₂ :=
    { carrier := D₁.toSubmodule ⊓ D₂.toSubmodule
      comul_mem' := fun {c} hc ↦ by
        let fam : Bool → Submodule K C := fun b ↦ cond b D₁.toSubmodule D₂.toSubmodule
        have hinf : D₁.toSubmodule ⊓ D₂.toSubmodule = ⨅ b, fam b := by rw [iInf_bool_eq]; rfl
        change Coalgebra.comul (R := K) c ∈
          LinearMap.range (TensorProduct.mapIncl (D₁.toSubmodule ⊓ D₂.toSubmodule)
            (D₁.toSubmodule ⊓ D₂.toSubmodule))
        rw [hinf, Submodule.iInf_range_mapIncl, Submodule.mem_iInf]
        rintro (_ | _)
        · exact D₂.comul_mem hc.2
        · exact D₁.comul_mem hc.1 }

/-- Arbitrary intersection `sInf S` of subcoalgebras over a field `K`. -/
instance instInfSet : InfSet (Subcoalgebra K C) where
  sInf S :=
    { carrier := ⨅ D : S, (D : Subcoalgebra K C).toSubmodule
      comul_mem' := fun {c} hc ↦ by
        change Coalgebra.comul (R := K) c ∈
          LinearMap.range (TensorProduct.mapIncl (⨅ D : S, (D : Subcoalgebra K C).toSubmodule)
            (⨅ D : S, (D : Subcoalgebra K C).toSubmodule))
        rw [Submodule.iInf_range_mapIncl, Submodule.mem_iInf]
        exact fun D ↦ D.val.comul_mem ((Submodule.mem_iInf _).mp hc D) }

/-- Underlying submodule of the binary intersection `D₁ ⊓ D₂` of subcoalgebras over a field. -/
@[simp]
theorem inf_toSubmodule (D₁ D₂ : Subcoalgebra K C) :
    (D₁ ⊓ D₂).toSubmodule = D₁.toSubmodule ⊓ D₂.toSubmodule := (rfl)

/-- Underlying submodule of the set-indexed infimum `sInf S` of subcoalgebras over a field. -/
@[simp]
theorem sInf_toSubmodule (S : Set (Subcoalgebra K C)) :
    (sInf S).toSubmodule = ⨅ D : S, (D : Subcoalgebra K C).toSubmodule := (rfl)

/-- Underlying submodule of the indexed infimum `⨅ i, D i` of subcoalgebras over a field. -/
@[simp]
theorem iInf_toSubmodule {ι : Sort*} (D : ι → Subcoalgebra K C) :
    (⨅ i, D i).toSubmodule = ⨅ i, (D i).toSubmodule := by
  rw [iInf, sInf_toSubmodule]; ext c; simp [Submodule.mem_iInf]

/-- Complete lattice structure on `TauCeti.Subcoalgebra K C` over a field `K`. -/
instance instCompleteLattice : CompleteLattice (Subcoalgebra K C) where
  le := (· ≤ ·); lt := (· < ·)
  le_refl := le_refl; le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge; le_antisymm _ _ := le_antisymm
  sup := (· ⊔ ·); le_sup_left _ _ := le_sup_left; le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf := (· ⊓ ·)
  inf_le_left _ _ := toSubmodule_le_toSubmodule.mp inf_le_left
  inf_le_right _ _ := toSubmodule_le_toSubmodule.mp inf_le_right
  le_inf _ _ _ h₁ h₂ := toSubmodule_le_toSubmodule.mp
    (le_inf (toSubmodule_le_toSubmodule.mpr h₁) (toSubmodule_le_toSubmodule.mpr h₂))
  sSup := sSup; isLUB_sSup := isLUB_sSup
  sInf := sInf
  isGLB_sInf S :=
    ⟨fun D hD ↦ toSubmodule_le_toSubmodule.mp
        (iInf_le (fun E : S ↦ (E : Subcoalgebra K C).toSubmodule) ⟨D, hD⟩),
     fun _ hD ↦ toSubmodule_le_toSubmodule.mp
        (le_iInf fun E : S ↦ toSubmodule_le_toSubmodule.mpr (hD E.property))⟩
  top := ⊤; le_top _ := le_top; bot := ⊥; bot_le _ := bot_le

end TauCeti.Subcoalgebra

end SubspaceTensorIntersections

/-! ### Unbundled subbialgebras and Porst's subalgebra-generation theorem -/

section SubbialgebrasUnbundled

open scoped TensorProduct

universe u v w

/-- The underlying `R`-linear map of `Algebra.TensorProduct.map S.val S.val` coincides with
`TensorProduct.map (Subalgebra.toSubmodule S).subtype (Subalgebra.toSubmodule S).subtype`. -/
theorem Subalgebra.toLinearMap_tensorProductMap_val {R : Type u} [CommSemiring R]
    {B : Type v} [Semiring B] [Algebra R B] (S : Subalgebra R B) :
    (Algebra.TensorProduct.map S.val S.val).toLinearMap =
      TensorProduct.map (Subalgebra.toSubmodule S).subtype (Subalgebra.toSubmodule S).subtype :=
  TensorProduct.ext' fun _ _ ↦ rfl

variable {R : Type u} [CommSemiring R] {B : Type v} [Semiring B] [Bialgebra R B]

/-- An `R`-subalgebra `S` of an `R`-bialgebra `B` is a **subbialgebra** if comultiplication carries
`S` into the image of `S ⊗[R] S` inside `B ⊗[R] B`. -/
def Subalgebra.IsSubbialgebra (S : Subalgebra R B) : Prop :=
  ∀ ⦃x : B⦄, x ∈ S →
    Coalgebra.comul (R := R) x ∈
      LinearMap.range
        (TensorProduct.map (Subalgebra.toSubmodule S).subtype (Subalgebra.toSubmodule S).subtype)

/-- Definitional unfolding of `Subalgebra.IsSubbialgebra`. -/
theorem Subalgebra.isSubbialgebra_def (S : Subalgebra R B) :
    S.IsSubbialgebra =
      (∀ ⦃x : B⦄, x ∈ S →
        Coalgebra.comul (R := R) x ∈
          LinearMap.range (TensorProduct.map (Subalgebra.toSubmodule S).subtype
            (Subalgebra.toSubmodule S).subtype)) := (rfl)

/-- Characterization of `Subalgebra.IsSubbialgebra` by membership of `Δ(x)` in the tensor square. -/
@[grind =]
theorem Subalgebra.isSubbialgebra_iff (S : Subalgebra R B) :
    S.IsSubbialgebra ↔
      ∀ ⦃x : B⦄, x ∈ S →
        Coalgebra.comul (R := R) x ∈
          LinearMap.range (TensorProduct.map (Subalgebra.toSubmodule S).subtype
            (Subalgebra.toSubmodule S).subtype) :=
  Iff.rfl

/-- Porst's subbialgebra generation criterion: if every generator `x ∈ s` has comultiplication in
the tensor square of `Algebra.adjoin R s`, then `Algebra.adjoin R s` is a subbialgebra of `B`. -/
theorem Subalgebra.IsSubbialgebra.adjoin_of_subset {s : Set B}
    (hs : ∀ ⦃x : B⦄, x ∈ s → Coalgebra.comul (R := R) x ∈
      LinearMap.range (TensorProduct.map
        (Subalgebra.toSubmodule (Algebra.adjoin R s)).subtype
        (Subalgebra.toSubmodule (Algebra.adjoin R s)).subtype)) :
    (Algebra.adjoin R s).IsSubbialgebra := by
  let A := Algebra.adjoin R s
  let T : Subalgebra R B :=
    ((Algebra.TensorProduct.map A.val A.val).range).comap (Bialgebra.comulAlgHom R B)
  have hle : A ≤ T := Algebra.adjoin_le fun x hx ↦ by
    change Bialgebra.comulAlgHom R B x ∈ (Algebra.TensorProduct.map A.val A.val).range
    rw [AlgHom.mem_range, Bialgebra.comulAlgHom_apply]
    obtain ⟨z, hz⟩ := hs hx
    exact ⟨z, (LinearMap.congr_fun A.toLinearMap_tensorProductMap_val z).trans hz⟩
  intro x hx
  obtain ⟨z, hz⟩ := hle hx
  exact ⟨z, (LinearMap.congr_fun A.toLinearMap_tensorProductMap_val z).symm.trans hz⟩

/-- The bottom subalgebra `⊥ = im(R → B)` is a subbialgebra of `B`. -/
theorem Subalgebra.IsSubbialgebra.bot : (⊥ : Subalgebra R B).IsSubbialgebra := by
  rw [← Algebra.adjoin_empty R B]
  exact Subalgebra.IsSubbialgebra.adjoin_of_subset fun _ hx ↦ False.elim hx

/-- The top subalgebra `⊤ = B` is a subbialgebra of `B`. -/
theorem Subalgebra.IsSubbialgebra.top : (⊤ : Subalgebra R B).IsSubbialgebra :=
  fun x _ ↦ (⊤ : TauCeti.Subcoalgebra R B).comul_mem (TauCeti.Subcoalgebra.mem_top x)

/-- For any subcoalgebra `D : TauCeti.Subcoalgebra R B`, the `R`-subalgebra `Algebra.adjoin R D`
generated by `D` is a subbialgebra of `B`. -/
theorem Subalgebra.IsSubbialgebra.adjoin_subcoalgebra (D : TauCeti.Subcoalgebra R B) :
    (Algebra.adjoin R (D : Set B)).IsSubbialgebra := by
  have hle : D.toSubmodule ≤ Subalgebra.toSubmodule (Algebra.adjoin R (D : Set B)) :=
    fun _ hx ↦ Algebra.subset_adjoin hx
  exact Subalgebra.IsSubbialgebra.adjoin_of_subset fun _ hx ↦
    TensorProduct.range_mapIncl_mono hle hle (D.comul_mem hx)

/-- The binary join `S₁ ⊔ S₂` of two subbialgebras is a subbialgebra. -/
theorem Subalgebra.IsSubbialgebra.sup {S₁ S₂ : Subalgebra R B}
    (h₁ : S₁.IsSubbialgebra) (h₂ : S₂.IsSubbialgebra) : (S₁ ⊔ S₂).IsSubbialgebra := by
  rw [Algebra.sup_def]
  refine Subalgebra.IsSubbialgebra.adjoin_of_subset ?_
  rintro x (hx | hx)
  · have hle : Subalgebra.toSubmodule S₁ ≤
        Subalgebra.toSubmodule (Algebra.adjoin R (S₁ ∪ S₂ : Set B)) :=
      Subalgebra.toSubmodule.monotone (le_sup_left : S₁ ≤ S₁ ⊔ S₂)
    exact TensorProduct.range_mapIncl_mono hle hle (h₁ hx)
  · have hle : Subalgebra.toSubmodule S₂ ≤
        Subalgebra.toSubmodule (Algebra.adjoin R (S₁ ∪ S₂ : Set B)) :=
      Subalgebra.toSubmodule.monotone (le_sup_right : S₂ ≤ S₁ ⊔ S₂)
    exact TensorProduct.range_mapIncl_mono hle hle (h₂ hx)

/-- Any set-indexed supremum `sSup 𝒜` of subbialgebras is a subbialgebra. -/
theorem Subalgebra.IsSubbialgebra.sSup {𝒜 : Set (Subalgebra R B)}
    (h𝒜 : ∀ S ∈ 𝒜, S.IsSubbialgebra) : (sSup 𝒜).IsSubbialgebra := by
  rw [Algebra.sSup_def]
  refine Subalgebra.IsSubbialgebra.adjoin_of_subset ?_
  rintro x ⟨_, ⟨S, hS, rfl⟩, hx⟩
  have hle : Subalgebra.toSubmodule S ≤
      Subalgebra.toSubmodule (Algebra.adjoin R (⋃₀ (SetLike.coe '' 𝒜))) :=
    Subalgebra.toSubmodule.monotone (le_sSup hS)
  exact TensorProduct.range_mapIncl_mono hle hle (h𝒜 S hS hx)

/-- Any indexed supremum `⨆ i, S i` of subbialgebras is a subbialgebra. -/
theorem Subalgebra.IsSubbialgebra.iSup {ι : Sort*} {S : ι → Subalgebra R B}
    (hS : ∀ i, (S i).IsSubbialgebra) : (⨆ i, S i).IsSubbialgebra := by
  rw [_root_.iSup]
  exact Subalgebra.IsSubbialgebra.sSup (by rintro _ ⟨i, rfl⟩; exact hS i)

/-- Direct image of a subbialgebra along a bialgebra homomorphism `φ : B →ₐc[R] B'` is a
subbialgebra. -/
theorem Subalgebra.IsSubbialgebra.map {B' : Type w} [Semiring B'] [Bialgebra R B']
    (φ : B →ₐc[R] B') {S : Subalgebra R B} (hS : S.IsSubbialgebra) :
    (S.map (φ : B →ₐ[R] B')).IsSubbialgebra := by
  let D : TauCeti.Subcoalgebra R B := TauCeti.Subcoalgebra.ofSubmodule (Subalgebra.toSubmodule S) hS
  have heq : Subalgebra.toSubmodule (S.map (φ : B →ₐ[R] B')) =
      (D.map φ.toCoalgHom).toSubmodule := by
    ext y
    rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_map, TauCeti.Subcoalgebra.mem_toSubmodule,
      TauCeti.Subcoalgebra.mem_map]
    exact Iff.rfl
  intro y hy
  have hy' : y ∈ D.map φ.toCoalgHom := by
    rw [← TauCeti.Subcoalgebra.mem_toSubmodule, ← heq]; exact hy
  have hmem := (D.map φ.toCoalgHom).comul_mem hy'
  rw [← TauCeti.Subcoalgebra.toSubmodule_carrier, ← heq] at hmem
  exact hmem

end SubbialgebrasUnbundled

/-! ### Bundled subbialgebras over a commutative semiring -/

section SubbialgebrasBundled

open scoped TensorProduct

universe u v w

namespace TauCeti

/-- Bundled subbialgebra of an `R`-bialgebra `B`, extending `Subalgebra R B` with tensor-square
comultiplication stability. -/
@[ext]
structure Subbialgebra (R : Type u) (B : Type v) [CommSemiring R] [Semiring B]
    [Bialgebra R B] extends Subalgebra R B where
  /-- Comultiplication maps elements of `toSubalgebra` into `toSubalgebra ⊗[R] toSubalgebra`. -/
  isSubbialgebra' : toSubalgebra.IsSubbialgebra

namespace Subbialgebra

section CommSemiring

variable {R : Type u} [CommSemiring R] {B : Type v} [Semiring B] [Bialgebra R B]

/-- `SetLike` instance on `TauCeti.Subbialgebra R B`. -/
instance instSetLike : SetLike (Subbialgebra R B) B where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by ext x; exact Set.ext_iff.mp h x

/-- `SubsemiringClass` instance on `TauCeti.Subbialgebra R B`. -/
instance instSubsemiringClass : SubsemiringClass (Subbialgebra R B) B where
  add_mem {S} := S.toSubalgebra.add_mem
  zero_mem {S} := S.toSubalgebra.zero_mem
  mul_mem {S} := S.toSubalgebra.mul_mem
  one_mem {S} := S.toSubalgebra.one_mem

/-- `SMulMemClass` instance on `TauCeti.Subbialgebra R B`. -/
instance instSMulMemClass : SMulMemClass (Subbialgebra R B) R B where
  smul_mem {S} r _ hx := S.toSubalgebra.smul_mem hx r

/-- Induced `Algebra R` instance on the carrier subtype `S` of a bundled `Subbialgebra`. -/
instance instAlgebra (S : Subbialgebra R B) : Algebra R S where
  algebraMap := (algebraMap R B).codRestrict S fun r ↦ S.toSubalgebra.algebraMap_mem r
  commutes' _ _ := Subtype.ext <| Algebra.commutes _ _
  smul_def' _ _ := Subtype.ext <| Algebra.smul_def _ _

/-- Canonical inclusion `R`-algebra homomorphism `S →ₐ[R] B`. -/
@[expose] def val (S : Subbialgebra R B) : S →ₐ[R] B where
  toFun := Subtype.val
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

/-- Definitional unfolding of `Subbialgebra.val`. -/
theorem val_def (S : Subbialgebra R B) : S.val = S.toSubalgebra.val := (rfl)

/-- Coercion of `S.val x` equals `(x : B)`. -/
@[simp, grind =]
theorem val_apply (S : Subbialgebra R B) (x : S) : S.val x = (x : B) := (rfl)

/-- Partial order on `TauCeti.Subbialgebra R B` by set inclusion. -/
instance instPartialOrder : PartialOrder (Subbialgebra R B) :=
  PartialOrder.ofSetLike (Subbialgebra R B)

/-- Membership in `S.toSubalgebra` is equivalent to membership in `S`. -/
@[simp]
theorem mem_toSubalgebra {S : Subbialgebra R B} {x : B} : x ∈ S.toSubalgebra ↔ x ∈ S := Iff.rfl

/-- The underlying set of `S.toSubalgebra` equals `(S : Set B)`. -/
@[simp]
theorem coe_toSubalgebra (S : Subbialgebra R B) : (S.toSubalgebra : Set B) = (S : Set B) := (rfl)

/-- Inclusion of bundled subbialgebras is equivalent to inclusion of their underlying
`R`-subalgebras. -/
theorem toSubalgebra_le_toSubalgebra {S₁ S₂ : Subbialgebra R B} :
    S₁.toSubalgebra ≤ S₂.toSubalgebra ↔ S₁ ≤ S₂ := Iff.rfl

/-- Every bundled `Subbialgebra` satisfies `Subalgebra.IsSubbialgebra` on `toSubalgebra`. -/
theorem isSubbialgebra (S : Subbialgebra R B) : S.toSubalgebra.IsSubbialgebra :=
  S.isSubbialgebra'

/-- Forgetful conversion from `TauCeti.Subbialgebra R B` to `TauCeti.Subcoalgebra R B`. -/
def toSubcoalgebra (S : Subbialgebra R B) : Subcoalgebra R B :=
  Subcoalgebra.ofSubmodule (Subalgebra.toSubmodule S.toSubalgebra)
    ((Subalgebra.isSubbialgebra_iff S.toSubalgebra).mp S.isSubbialgebra)

/-- Membership in `S.toSubcoalgebra` is equivalent to membership in `S`. -/
@[simp, grind =]
theorem mem_toSubcoalgebra {S : Subbialgebra R B} {x : B} : x ∈ S.toSubcoalgebra ↔ x ∈ S := Iff.rfl

/-- The underlying `R`-submodule of `S.toSubcoalgebra` equals
`Subalgebra.toSubmodule S.toSubalgebra`. -/
@[simp, grind =]
theorem toSubmodule_toSubcoalgebra (S : Subbialgebra R B) :
    S.toSubcoalgebra.toSubmodule = Subalgebra.toSubmodule S.toSubalgebra := (rfl)

/-- Order embedding of `TauCeti.Subbialgebra R B` into `Subalgebra R B`. -/
def toSubalgebraOrderEmbedding : Subbialgebra R B ↪o Subalgebra R B where
  toFun := Subbialgebra.toSubalgebra
  inj' S₁ S₂ h := by ext x; exact SetLike.ext_iff.mp h x
  map_rel_iff' := Iff.rfl

/-- Applying `toSubalgebraOrderEmbedding` to `S` returns `S.toSubalgebra`. -/
@[simp, grind =]
theorem toSubalgebraOrderEmbedding_apply (S : Subbialgebra R B) :
    toSubalgebraOrderEmbedding S = S.toSubalgebra := (rfl)

/-- Bottom subbialgebra `⊥ = im(R → B)`. -/
instance instBot : Bot (Subbialgebra R B) where bot := ⟨⊥, Subalgebra.IsSubbialgebra.bot⟩

/-- Top subbialgebra `⊤ = B`. -/
instance instTop : Top (Subbialgebra R B) where top := ⟨⊤, Subalgebra.IsSubbialgebra.top⟩

/-- Binary join `S₁ ⊔ S₂` of bundled subbialgebras. -/
instance instMax : Max (Subbialgebra R B) where
  max S₁ S₂ := ⟨S₁.toSubalgebra ⊔ S₂.toSubalgebra, S₁.isSubbialgebra.sup S₂.isSubbialgebra⟩

/-- Arbitrary supremum `sSup 𝒜` of bundled subbialgebras. -/
instance instSupSet : SupSet (Subbialgebra R B) where
  sSup 𝒜 := ⟨⨆ S ∈ 𝒜, S.toSubalgebra,
    Subalgebra.IsSubbialgebra.iSup fun S ↦
      Subalgebra.IsSubbialgebra.iSup fun _ ↦ S.isSubbialgebra⟩

/-- The underlying subalgebra of `⊥ : Subbialgebra R B` is `⊥`. -/
@[simp] theorem toSubalgebra_bot : (⊥ : Subbialgebra R B).toSubalgebra = ⊥ := (rfl)

/-- The underlying subalgebra of `⊤ : Subbialgebra R B` is `⊤`. -/
@[simp] theorem toSubalgebra_top : (⊤ : Subbialgebra R B).toSubalgebra = ⊤ := (rfl)

/-- The underlying subalgebra of `S₁ ⊔ S₂` is `S₁.toSubalgebra ⊔ S₂.toSubalgebra`. -/
@[simp]
theorem toSubalgebra_sup (S₁ S₂ : Subbialgebra R B) :
    (S₁ ⊔ S₂).toSubalgebra = S₁.toSubalgebra ⊔ S₂.toSubalgebra := (rfl)

/-- The underlying subalgebra of `sSup 𝒜` is `⨆ S ∈ 𝒜, S.toSubalgebra`. -/
@[simp]
theorem toSubalgebra_sSup (𝒜 : Set (Subbialgebra R B)) :
    (sSup 𝒜).toSubalgebra = ⨆ S ∈ 𝒜, S.toSubalgebra := (rfl)

/-- Join-semilattice structure on `TauCeti.Subbialgebra R B`. -/
instance instSemilatticeSup : SemilatticeSup (Subbialgebra R B) where
  sup := (· ⊔ ·)
  le_sup_left _ _ := toSubalgebra_le_toSubalgebra.mp le_sup_left
  le_sup_right _ _ := toSubalgebra_le_toSubalgebra.mp le_sup_right
  sup_le _ _ _ h₁ h₂ := toSubalgebra_le_toSubalgebra.mp
    (sup_le (toSubalgebra_le_toSubalgebra.mpr h₁) (toSubalgebra_le_toSubalgebra.mpr h₂))

/-- `CompleteSemilatticeSup` structure on `TauCeti.Subbialgebra R B`. -/
instance instCompleteSemilatticeSup : CompleteSemilatticeSup (Subbialgebra R B) where
  sSup := sSup
  isLUB_sSup 𝒜 :=
    ⟨fun S hS ↦ toSubalgebra_le_toSubalgebra.mp
        (le_iSup₂ (f := fun (T : Subbialgebra R B) (_ : T ∈ 𝒜) ↦ T.toSubalgebra) S hS),
     fun _ hT ↦ toSubalgebra_le_toSubalgebra.mp
        (iSup₂_le fun _ hS ↦ toSubalgebra_le_toSubalgebra.mpr (hT hS))⟩

/-- The underlying subalgebra of `⨆ i, S i` is `⨆ i, (S i).toSubalgebra`. -/
@[simp]
theorem toSubalgebra_iSup {ι : Sort*} (S : ι → Subbialgebra R B) :
    (⨆ i, S i).toSubalgebra = ⨆ i, (S i).toSubalgebra := by
  change (sSup (Set.range S)).toSubalgebra = ⨆ i, (S i).toSubalgebra
  rw [toSubalgebra_sSup, iSup_range]

/-- `OrderBot` instance on `TauCeti.Subbialgebra R B`. -/
instance instOrderBot : OrderBot (Subbialgebra R B) where
  bot := ⊥; bot_le _ := toSubalgebra_le_toSubalgebra.mp bot_le

/-- `OrderTop` instance on `TauCeti.Subbialgebra R B`. -/
instance instOrderTop : OrderTop (Subbialgebra R B) where
  top := ⊤; le_top _ := toSubalgebra_le_toSubalgebra.mp le_top

/-- Bundled `Subbialgebra` generated by a bundled `TauCeti.Subcoalgebra` `D`. -/
def adjoin (D : Subcoalgebra R B) : Subbialgebra R B :=
  ⟨Algebra.adjoin R (D : Set B), Subalgebra.IsSubbialgebra.adjoin_subcoalgebra D⟩

/-- The underlying subalgebra of `adjoin D` is `Algebra.adjoin R (D : Set B)`. -/
@[simp, grind =]
theorem toSubalgebra_adjoin (D : Subcoalgebra R B) :
    (adjoin D).toSubalgebra = Algebra.adjoin R (D : Set B) := (rfl)

/-- Every element of a subcoalgebra `D` belongs to the subbialgebra `adjoin D` it generates. -/
theorem subset_adjoin (D : Subcoalgebra R B) : (D : Set B) ⊆ (adjoin D : Set B) :=
  Algebra.subset_adjoin

/-- Direct image of a bundled `Subbialgebra` along a bialgebra homomorphism `φ : B →ₐc[R] B'`. -/
def map {B' : Type w} [Semiring B'] [Bialgebra R B']
    (φ : B →ₐc[R] B') (S : Subbialgebra R B) : Subbialgebra R B' :=
  ⟨S.toSubalgebra.map (φ : B →ₐ[R] B'), S.isSubbialgebra.map φ⟩

/-- The underlying subalgebra of `S.map φ` is `S.toSubalgebra.map (φ : B →ₐ[R] B')`. -/
@[simp, grind =]
theorem toSubalgebra_map {B' : Type w} [Semiring B'] [Bialgebra R B']
    (φ : B →ₐc[R] B') (S : Subbialgebra R B) :
    (S.map φ).toSubalgebra = S.toSubalgebra.map (φ : B →ₐ[R] B') := (rfl)

/-- Membership characterization for `S.map φ`: `y ∈ S.map φ ↔ ∃ x ∈ S, φ x = y`. -/
@[simp, grind =]
theorem mem_map {B' : Type w} [Semiring B'] [Bialgebra R B']
    {φ : B →ₐc[R] B'} {S : Subbialgebra R B} {y : B'} :
    y ∈ S.map φ ↔ ∃ x ∈ S, φ x = y := Iff.rfl

/-- Order isomorphism between posets of bundled subbialgebras induced by a bialgebra equivalence
`e : B ≃ₐc[R] B'`. -/
def mapEquiv {B' : Type w} [Semiring B'] [Bialgebra R B']
    (e : B ≃ₐc[R] B') : Subbialgebra R B ≃o Subbialgebra R B' where
  toFun := map e.toBialgHom
  invFun := map e.symm.toBialgHom
  left_inv S := by ext x; simp
  right_inv S' := by ext y; simp
  map_rel_iff' {S₁ S₂} :=
    ⟨fun h x hx ↦ by
      obtain ⟨b, hb, hbe⟩ := h (⟨x, hx, rfl⟩ : e x ∈ S₁.map e.toBialgHom)
      exact e.injective hbe ▸ hb,
     by rintro h _ ⟨x, hx, rfl⟩; exact ⟨x, h hx, rfl⟩⟩

/-- Applying `mapEquiv e` to `S` gives `S.map e.toBialgHom`. -/
@[simp, grind =]
theorem mapEquiv_apply {B' : Type w} [Semiring B'] [Bialgebra R B']
    (e : B ≃ₐc[R] B') (S : Subbialgebra R B) : mapEquiv e S = S.map e.toBialgHom := (rfl)

/-- The inverse of `mapEquiv e` is `mapEquiv e.symm`. -/
@[simp, grind =]
theorem mapEquiv_symm {B' : Type w} [Semiring B'] [Bialgebra R B']
    (e : B ≃ₐc[R] B') : (mapEquiv e).symm = mapEquiv e.symm := (rfl)

/-- `mapEquiv (BialgEquiv.refl R B)` is the identity order isomorphism. -/
@[simp]
theorem mapEquiv_refl : mapEquiv (BialgEquiv.refl R B) = OrderIso.refl (Subbialgebra R B) := by
  ext S x; simp

end CommSemiring

section CommRing

variable {R : Type u} [CommRing R] {B : Type v} [Ring B] [Bialgebra R B]

/-- `SubringClass` instance on `TauCeti.Subbialgebra R B` over a commutative ring `R` and ring
`B`. -/
instance instSubringClass : SubringClass (Subbialgebra R B) B :=
  { Subbialgebra.instSubsemiringClass with neg_mem := fun {S _} hx ↦ S.toSubalgebra.neg_mem hx }

end CommRing

end Subbialgebra

end TauCeti

/-- Range of a bialgebra homomorphism `φ : B →ₐc[R] B'` as a bundled `TauCeti.Subbialgebra`. -/
def BialgHom.rangeBialg {R : Type u} [CommSemiring R] {B : Type v} [Semiring B] [Bialgebra R B]
    {B' : Type w} [Semiring B'] [Bialgebra R B'] (φ : B →ₐc[R] B') : TauCeti.Subbialgebra R B' where
  toSubalgebra := (φ : B →ₐ[R] B').range
  isSubbialgebra' := by
    have heq : (φ : B →ₐ[R] B').range = (⊤ : Subalgebra R B).map (φ : B →ₐ[R] B') := by ext y; simp
    rw [heq]; exact Subalgebra.IsSubbialgebra.top.map φ

/-- Membership characterization for `φ.rangeBialg`: `y ∈ φ.rangeBialg ↔ ∃ x : B, φ x = y`. -/
@[simp, grind =]
theorem BialgHom.mem_rangeBialg {R : Type u} [CommSemiring R] {B : Type v} [Semiring B]
    [Bialgebra R B] {B' : Type w} [Semiring B'] [Bialgebra R B']
    {φ : B →ₐc[R] B'} {y : B'} :
    y ∈ φ.rangeBialg ↔ ∃ x : B, φ x = y := Iff.rfl

/-- The underlying subalgebra of `φ.rangeBialg` is `(φ : B →ₐ[R] B').range`. -/
@[simp, grind =]
theorem BialgHom.toSubalgebra_rangeBialg {R : Type u} [CommSemiring R] {B : Type v} [Semiring B]
    [Bialgebra R B] {B' : Type w} [Semiring B'] [Bialgebra R B'] (φ : B →ₐc[R] B') :
    φ.rangeBialg.toSubalgebra = (φ : B →ₐ[R] B').range := (rfl)

end SubbialgebrasBundled

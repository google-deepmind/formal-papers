module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
import PaperLib.Algebra.Group.GroupAction.NormalizerOrbit

/-!
# Equivariant Linear Maps, Contragredient Function Actions, and the Intrinsic Brauer Construction

This module lays the core definitions for the intrinsic Brauer construction
$M(P) = M^P / \sum_{Q < P} \mathrm{im}(\mathrm{Tr}_Q^P)$:

- Finite-conjugation `Finite` instances for mapped and conjugated subgroups.
- $G$-equivariant $R$-linear maps (`MulAction.IsEquivariantLinearMap`) and equivariant retracts
  (`MulAction.IsEquivariantRetract`).
- The contragredient `DistribMulAction` of $G$ on $X \to R$
  (`MulAction.instDistribMulActionPermFun`, scoped under `MulAction.PermFun`), with non-tautology
  witnesses on $\mathrm{Fin}\,2$ and $\mathrm{Fin}\,3$.
- Fixed-point submodules $M^P$ (`MulAction.fixedPointsSubmodule`), subgroup relative trace maps
  $\mathrm{Tr}_Q^P : M^Q \to_R M^P$ (`MulAction.subgroupRelativeTraceMap`), proper subgroup trace
  submodules (`MulAction.properSubgroupTraceSubmodule`, `MulAction.relativeTraceSumSubmodule`), and
  the intrinsic Brauer quotient `MulAction.IntrinsicBrauerQuotient` with its canonical projection
  `MulAction.intrinsicBrauerQuotientMk`.

## Main declarations

- `Subgroup.instFiniteSubgroupMapEnd`, `Subgroup.instFiniteConjPointwiseSMul`.
- `MulAction.IsEquivariantLinearMap`, `MulAction.IsEquivariantRetract`,
  `MulAction.instDistribMulActionPermFun`, `MulAction.instSMulCommClassPermFun`,
  `MulAction.not_isEquivariantLinearMap_single_comp_proj`,
  `MulAction.not_isEquivariantRetract_const_perm_fin_three`.
- `MulAction.fixedPointsSubmodule`, `MulAction.subgroupRelativeTraceMap`,
  `MulAction.properSubgroupTraceSubmodule`, `MulAction.relativeTraceSumSubmodule`,
  `MulAction.IntrinsicBrauerQuotient`, `MulAction.intrinsicBrauerQuotientMk`.
-/

@[expose] public section
open scoped Pointwise

namespace Subgroup
variable {G : Type*} [Group G]
/-- Image of a finite subgroup $P \le G$ under any group endomorphism $f : G \to^* G$ is finite. -/
instance instFiniteSubgroupMapEnd (f : G →* G) (P : Subgroup G) [Finite P] :
    Finite (Subgroup.map f P) := Finite.of_surjective (f.subgroupMap P) (f.subgroupMap_surjective P)

/-- Conjugating a finite subgroup $P \le G$ by $g \in G$ produces a finite subgroup $g P g^{-1}$. -/
instance instFiniteConjPointwiseSMul (g : G) (P : Subgroup G) [Finite P] :
    Finite (MulAut.conj g • P : Subgroup G) :=
  Subgroup.instFiniteSubgroupMapEnd (MulAut.conj g : G →* G) P
end Subgroup

namespace MulAction

section EquivariantLinearMaps
variable {R G M N K : Type*} [Semiring R] [Monoid G] [AddCommMonoid M] [Module R M]
  [DistribMulAction G M] [AddCommMonoid N] [Module R N] [DistribMulAction G N]
  [AddCommMonoid K] [Module R K] [DistribMulAction G K]

variable (G) in
/-- An $R$-linear map $f : M \to_R N$ is $G$-equivariant if $f(g \cdot m) = g \cdot f(m)$. -/
def IsEquivariantLinearMap (f : M →ₗ[R] N) : Prop := ∀ (g : G) (m : M), f (g • m) = g • f m

@[simp, grind =] lemma isEquivariantLinearMap_iff {f : M →ₗ[R] N} :
    IsEquivariantLinearMap G f ↔ ∀ (g : G) (m : M), f (g • m) = g • f m := Iff.rfl

/-- Equivalence between `MulAction.IsEquivariantLinearMap` and `MulAction.IsEquivariant`. -/
lemma isEquivariantLinearMap_iff_isEquivariant {f : M →ₗ[R] N} :
    IsEquivariantLinearMap G f ↔ IsEquivariant G (f : M → N) := Iff.rfl

/-- The identity $R$-linear map on $M$ is $G$-equivariant. -/
lemma isEquivariantLinearMap_id : IsEquivariantLinearMap G (LinearMap.id : M →ₗ[R] M) :=
  fun _ _ ↦ rfl

/-- Composition preserves $G$-equivariant $R$-linear maps. -/
lemma IsEquivariantLinearMap.comp {g : N →ₗ[R] K} {f : M →ₗ[R] N}
    (hg : IsEquivariantLinearMap G g) (hf : IsEquivariantLinearMap G f) :
    IsEquivariantLinearMap G (g.comp f) := fun x m ↦ by simp [hf x m, hg x (f m)]

/-- The zero $R$-linear map is $G$-equivariant. -/
lemma IsEquivariantLinearMap.zero : IsEquivariantLinearMap G (0 : M →ₗ[R] N) := fun _ _ ↦ by simp

/-- Pointwise sum of two $G$-equivariant $R$-linear maps is $G$-equivariant. -/
lemma IsEquivariantLinearMap.add {f₁ f₂ : M →ₗ[R] N} (h₁ : IsEquivariantLinearMap G f₁)
    (h₂ : IsEquivariantLinearMap G f₂) : IsEquivariantLinearMap G (f₁ + f₂) :=
  fun g m ↦ by simp [h₁ g m, h₂ g m]

/-- Inverse of a $G$-equivariant $R$-linear equivalence is $G$-equivariant. -/
lemma IsEquivariantLinearMap.symm {e : M ≃ₗ[R] N} (he : IsEquivariantLinearMap G e.toLinearMap) :
    IsEquivariantLinearMap G e.symm.toLinearMap :=
  fun g n ↦ e.injective (by simpa using (he g (e.symm n)).symm)

variable (R G M N) in
/-- $M$ is a $G$-equivariant $R$-linear retract of $N$ if $r \circ i = \mathrm{id}_M$ for some
$G$-equivariant $R$-linear maps $i : M \to_R N$ and $r : N \to_R M$. -/
def IsEquivariantRetract : Prop := ∃ (i : M →ₗ[R] N) (r : N →ₗ[R] M),
  IsEquivariantLinearMap G i ∧ IsEquivariantLinearMap G r ∧ r.comp i = LinearMap.id

@[simp, grind =] lemma isEquivariantRetract_iff :
    IsEquivariantRetract R G M N ↔ ∃ (i : M →ₗ[R] N) (r : N →ₗ[R] M),
      IsEquivariantLinearMap G i ∧ IsEquivariantLinearMap G r ∧ r.comp i = LinearMap.id := Iff.rfl

/-- Every $R[G]$-module is a $G$-equivariant $R$-linear retract of itself. -/
lemma IsEquivariantRetract.refl : IsEquivariantRetract R G M M :=
  ⟨LinearMap.id, LinearMap.id, isEquivariantLinearMap_id, isEquivariantLinearMap_id, rfl⟩

/-- Transitivity of $G$-equivariant $R$-linear retracts. -/
theorem IsEquivariantRetract.trans (hMN : IsEquivariantRetract R G M N)
    (hNK : IsEquivariantRetract R G N K) : IsEquivariantRetract R G M K := by
  rcases hMN with ⟨i₁, r₁, hi₁, hr₁, hc₁⟩; rcases hNK with ⟨i₂, r₂, hi₂, hr₂, hc₂⟩
  refine ⟨i₂.comp i₁, r₁.comp r₂, hi₂.comp hi₁, hr₁.comp hr₂, LinearMap.ext fun m ↦ ?_⟩
  simpa using (congrArg r₁ (LinearMap.congr_fun hc₂ (i₁ m))).trans (LinearMap.congr_fun hc₁ m)
end EquivariantLinearMaps

section PermFun
/-- Contragredient `DistribMulAction` of $G$ on $X \to R$ via $(g \cdot f)(x) = f(g^{-1} \cdot x)$,
scoped under `MulAction.PermFun` to avoid diamonds with target-wise `Pi.instSMul`. -/
@[instance_reducible]
def instDistribMulActionPermFun (R G X : Type*) [AddMonoid R] [Group G] [MulAction G X] :
    DistribMulAction G (X → R) where
  smul g f x := f (g⁻¹ • x)
  one_smul f := funext fun x ↦ (congrArg (f <| · • x) inv_one).trans (congrArg f (one_smul G x))
  mul_smul g₁ g₂ f := funext fun x ↦
    (congrArg (f <| · • x) (mul_inv_rev g₁ g₂)).trans (congrArg f (mul_smul g₂⁻¹ g₁⁻¹ x))
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
scoped[MulAction.PermFun] attribute [instance] instDistribMulActionPermFun
open scoped MulAction.PermFun

/-- Scalar multiplications by $G$ (via `MulAction.PermFun`) and $S$ on $R$ commute on $X \to R$. -/
theorem instSMulCommClassPermFun (S R G X : Type*) [AddMonoid R] [SMul S R] [Group G]
    [MulAction G X] : SMulCommClass G S (X → R) := ⟨fun _ _ _ ↦ rfl⟩
scoped[MulAction.PermFun] attribute [instance] instSMulCommClassPermFun
@[simp, grind =] lemma permFun_smul_apply {R G X : Type*} [AddMonoid R] [Group G] [MulAction G X]
    (g : G) (f : X → R) (x : X) : (g • f) x = f (g⁻¹ • x) := rfl

/-- Non-tautology witness for `MulAction.IsEquivariantLinearMap` on $\mathrm{Fin}\,2 \to R$. -/
theorem not_isEquivariantLinearMap_single_comp_proj {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ IsEquivariantLinearMap (Equiv.Perm (Fin 2))
      ((LinearMap.single R (fun _ : Fin 2 ↦ R) (0 : Fin 2)).comp
        (LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) (0 : Fin 2))) := fun h ↦ by
  have hswap := congrFun (h (Equiv.swap 0 1) (Pi.single 0 1)) 1; simp [permFun_smul_apply] at hswap

/-- Non-tautology witness for `MulAction.IsEquivariantRetract` over a nontrivial commutative ring
$R$: $\mathrm{Fin}\,2 \to R$ (trivial $\mathfrak{S}_3$-action) is not a retract of
$\mathrm{Fin}\,3 \to R$. -/
theorem not_isEquivariantRetract_const_perm_fin_three {R : Type*} [CommRing R] [Nontrivial R] :
    let _ : MulAction (Equiv.Perm (Fin 3)) (Fin 2) :=
      { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    ¬ IsEquivariantRetract R (Equiv.Perm (Fin 3)) (Fin 2 → R) (Fin 3 → R) := by
  dsimp only; let : MulAction (Equiv.Perm (Fin 3)) (Fin 2) :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  rintro ⟨i, r, hi, _, hcomp⟩
  let e₀ : Fin 2 → R := Pi.single 0 1; let e₁ : Fin 2 → R := Pi.single 1 1
  have hc (u : Fin 2 → R) (j : Fin 3) : i u j = i u 0 := by
    have hs : Equiv.swap (0 : Fin 3) j • u = u := rfl
    simpa [permFun_smul_apply] using congrFun ((hi (Equiv.swap 0 j) u).symm.trans (congrArg i hs)) 0
  have hi₀ : i e₀ = i e₀ 0 • fun _ ↦ 1 := funext fun j ↦ by simp [hc e₀ j]
  have hi₁ : i e₁ = i e₁ 0 • fun _ ↦ 1 := funext fun j ↦ by simp [hc e₁ j]
  have hrel : i e₁ 0 • i e₀ = i e₀ 0 • i e₁ := by
    conv_lhs => rw [hi₀]
    conv_rhs => rw [hi₁]
    rw [smul_smul, smul_smul, mul_comm]
  have hri (x) : r (i x) = x := LinearMap.congr_fun hcomp x
  have hrel' : i e₁ 0 • e₀ = i e₀ 0 • e₁ :=
    (by rw [map_smul, hri] : i e₁ 0 • e₀ = r (i e₁ 0 • i e₀)).trans (by rw [hrel, map_smul, hri])
  have hc₀ : i e₀ 0 = 0 := by simpa [e₀, e₁] using (congrFun hrel' (1 : Fin 2)).symm
  have he₀ : e₀ = 0 := by rw [← hri e₀, hi₀, hc₀, zero_smul, map_zero]
  exact one_ne_zero (by simpa [e₀] using congrFun he₀ (0 : Fin 2) : (1 : R) = 0)
end PermFun

section BrauerConstruction
variable {R G M : Type*} [CommRing R] [Group G]
  [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]

variable (R M) in
/-- The $P$-fixed submodule $M^P = \{m \in M \mid \forall u \in P,\; u \cdot m = m\} \le M$. -/
def fixedPointsSubmodule (P : Subgroup G) : Submodule R M where
  carrier := {m : M | ∀ u : P, (u : G) • m = m}
  add_mem' {a b} ha hb u := (smul_add (u : G) a b).trans (congrArg₂ (· + ·) (ha u) (hb u))
  zero_mem' u := smul_zero (u : G)
  smul_mem' r {a} ha u := (smul_comm (u : G) r a).trans (congrArg (r • ·) (ha u))

lemma fixedPointsSubmodule_def (P : Subgroup G) :
    (fixedPointsSubmodule R M P : Set M) = {m : M | ∀ u : P, (u : G) • m = m} := rfl

@[simp, grind =] lemma mem_fixedPointsSubmodule_iff {P : Subgroup G} {m : M} :
    m ∈ fixedPointsSubmodule R M P ↔ ∀ u : P, (u : G) • m = m := Iff.rfl

@[simp, grind =] lemma coe_fixedPointsSubmodule (P : Subgroup G) :
    (fixedPointsSubmodule R M P : Set M) = fixedPoints P M := rfl

/-- The fixed submodule of the trivial subgroup $\bot \le G$ is $\top$. -/
@[simp, grind =] lemma fixedPointsSubmodule_bot : fixedPointsSubmodule R M (⊥ : Subgroup G) = ⊤ :=
  eq_top_iff.mpr fun m _ ⟨u, hu⟩ ↦ by rcases Subgroup.mem_bot.mp hu with rfl; exact one_smul G m

/-- Subgroup inclusion reverses inclusion of fixed submodules: $P \le Q \implies M^Q \le M^P$. -/
lemma fixedPointsSubmodule_antitone : Antitone (fixedPointsSubmodule R M (G := G)) :=
  fun _ _ hPQ _ hm u ↦ hm ⟨u.val, hPQ u.property⟩

/-- Action on $Q$-fixed elements depends only on the left coset in $P / (Q \cap P)$. -/
lemma smul_eq_quotientOut_smul_of_mk_eq {P Q : Subgroup G} (m : fixedPointsSubmodule R M Q)
    {x : P} {q : P ⧸ Q.subgroupOf P} (hx : (QuotientGroup.mk x : P ⧸ Q.subgroupOf P) = q) :
    ((x : P) : G) • (m : M) = ((Quotient.out q : P) : G) • (m : M) :=
  PaperLib.MulAction.smul_eq_of_inv_mul_mem_of_mem_fixedPoints (by
    simpa [Subgroup.mem_subgroupOf] using
      QuotientGroup.eq.mp (hx.trans (QuotientGroup.out_eq' q).symm)) m.property

variable (R M) in
/-- Subgroup relative trace $\mathrm{Tr}_Q^P : M^Q \to_R M^P$ over $P / (Q \cap P)$. -/
noncomputable def subgroupRelativeTraceMap (P Q : Subgroup G) [Fintype (P ⧸ Q.subgroupOf P)] :
    fixedPointsSubmodule R M Q →ₗ[R] fixedPointsSubmodule R M P where
  toFun m := ⟨∑ q : P ⧸ Q.subgroupOf P, ((Quotient.out q : P) : G) • (m : M), fun u ↦ by
    rw [Finset.smul_sum]
    have ht (q : P ⧸ Q.subgroupOf P) : (u : G) • (((Quotient.out q : P) : G) • (m : M)) =
        ((Quotient.out (u • q) : P) : G) • (m : M) :=
      (mul_smul (u : G) _ _).symm.trans (smul_eq_quotientOut_smul_of_mk_eq
        (x := u * Quotient.out q) m (congrArg (u • ·) (QuotientGroup.out_eq' q)))
    simp_rw [ht]; exact Equiv.sum_comp (MulAction.toPerm u)
      fun q : P ⧸ Q.subgroupOf P ↦ ((Quotient.out q : P) : G) • (m : M)⟩
  map_add' m₁ m₂ := Subtype.ext <| (Finset.sum_congr rfl fun q _ ↦
    smul_add ((Quotient.out q : P) : G) (m₁ : M) (m₂ : M)).trans Finset.sum_add_distrib
  map_smul' r m := Subtype.ext <| (Finset.sum_congr rfl fun q _ ↦
    smul_comm ((Quotient.out q : P) : G) r (m : M)).trans Finset.smul_sum.symm

@[simp, grind =] lemma subgroupRelativeTraceMap_coe_apply (P Q : Subgroup G)
    [Fintype (P ⧸ Q.subgroupOf P)] (m : fixedPointsSubmodule R M Q) :
    (subgroupRelativeTraceMap R M P Q m : M) =
      ∑ q : P ⧸ Q.subgroupOf P, ((Quotient.out q : P) : G) • (m : M) := rfl

/-- The relative trace map $\mathrm{Tr}_P^P : M^P \to_R M^P$ from $P$ to itself is the identity. -/
@[simp, grind =] lemma subgroupRelativeTraceMap_self (P : Subgroup G)
    [Fintype (P ⧸ P.subgroupOf P)] : subgroupRelativeTraceMap R M P P = LinearMap.id := by
  ext m; let : Unique (P ⧸ P.subgroupOf P) := ⟨⟨QuotientGroup.mk 1⟩, fun q ↦ by
    rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩
    exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr (x⁻¹ * 1).property)⟩
  rw [LinearMap.id_apply, subgroupRelativeTraceMap_coe_apply, Finset.univ_unique,
    Finset.sum_singleton]; exact m.property _

/-- Transversal independence of $\mathrm{Tr}_Q^P$: for any section $s : P / (Q \cap P) \to P$
with $\pi(s(q)) = q$, $\mathrm{Tr}_Q^P(m) = \sum_{q \in P / (Q \cap P)} s(q) \cdot m$. -/
theorem subgroupRelativeTraceMap_coe_eq_sum_of_section (P Q : Subgroup G)
    [Fintype (P ⧸ Q.subgroupOf P)] (s : P ⧸ Q.subgroupOf P → P)
    (hs : ∀ q : P ⧸ Q.subgroupOf P, (QuotientGroup.mk (s q) : P ⧸ Q.subgroupOf P) = q)
    (m : fixedPointsSubmodule R M Q) : (subgroupRelativeTraceMap R M P Q m : M) =
      ∑ q : P ⧸ Q.subgroupOf P, ((s q : P) : G) • (m : M) :=
  Finset.sum_congr rfl fun q _ ↦ (smul_eq_quotientOut_smul_of_mk_eq m (hs q)).symm

section FiniteBrauerConstruction
variable (P : Subgroup G) [Finite P]
variable (R M) in
/-- Proper subgroup trace submodule $\sum_{Q < P} \mathrm{im}(\mathrm{Tr}_Q^P) \le M^P$ at $P$. -/
noncomputable def properSubgroupTraceSubmodule : Submodule R (fixedPointsSubmodule R M P) :=
  ⨆ (Q : Subgroup G) (_ : Q < P),
    have : Fintype (P ⧸ Q.subgroupOf P) := Fintype.ofFinite _
    LinearMap.range (subgroupRelativeTraceMap R M P Q)

lemma properSubgroupTraceSubmodule_def : properSubgroupTraceSubmodule R M P =
    ⨆ (Q : Subgroup G) (_ : Q < P),
      have : Fintype (P ⧸ Q.subgroupOf P) := Fintype.ofFinite _
      LinearMap.range (subgroupRelativeTraceMap R M P Q) := rfl

/-- For $Q < P$, $\mathrm{Tr}_Q^P(m)$ lies in `MulAction.properSubgroupTraceSubmodule`. -/
lemma subgroupRelativeTraceMap_mem_properSubgroupTraceSubmodule {Q : Subgroup G}
    [Fintype (P ⧸ Q.subgroupOf P)] (hQP : Q < P) (m : fixedPointsSubmodule R M Q) :
    subgroupRelativeTraceMap R M P Q m ∈ properSubgroupTraceSubmodule R M P :=
  Submodule.mem_iSup_of_mem Q (Submodule.mem_iSup_of_mem hQP
    (by convert LinearMap.mem_range_self (subgroupRelativeTraceMap R M P Q) m))

variable (R M) in
/-- Embedded proper subgroup trace submodule $M_{<P}^P \le M$ via $M^P \hookrightarrow M$. -/
noncomputable def relativeTraceSumSubmodule : Submodule R M :=
  (properSubgroupTraceSubmodule R M P).map (fixedPointsSubmodule R M P).subtype

lemma relativeTraceSumSubmodule_def : relativeTraceSumSubmodule R M P =
    (properSubgroupTraceSubmodule R M P).map (fixedPointsSubmodule R M P).subtype := rfl

@[simp, grind =] lemma mem_relativeTraceSumSubmodule_iff (m : M) :
    m ∈ relativeTraceSumSubmodule R M P ↔ ∃ hm : m ∈ fixedPointsSubmodule R M P,
      (⟨m, hm⟩ : fixedPointsSubmodule R M P) ∈ properSubgroupTraceSubmodule R M P :=
  ⟨fun ⟨⟨_, hx⟩, hmem, rfl⟩ ↦ ⟨hx, hmem⟩, fun ⟨hm, hmem⟩ ↦ ⟨⟨m, hm⟩, hmem, rfl⟩⟩

/-- The proper subgroup trace submodule $M_{<P}^P$ is contained in $M^P$. -/
lemma relativeTraceSumSubmodule_le_fixedPointsSubmodule :
    relativeTraceSumSubmodule R M P ≤ fixedPointsSubmodule R M P := by
  rintro _ ⟨x, _, rfl⟩; exact x.property

variable (R M) in
/-- Intrinsic Brauer quotient $M(P) = M^P / \sum_{Q < P} \mathrm{im}(\mathrm{Tr}_Q^P)$. -/
abbrev IntrinsicBrauerQuotient : Type _ :=
  (fixedPointsSubmodule R M P) ⧸ properSubgroupTraceSubmodule R M P

variable (R M) in
/-- Canonical surjective $R$-linear projection $\pi_P : M^P \to_R M(P)$. -/
noncomputable def intrinsicBrauerQuotientMk :
    fixedPointsSubmodule R M P →ₗ[R] IntrinsicBrauerQuotient R M P :=
  (properSubgroupTraceSubmodule R M P).mkQ

lemma intrinsicBrauerQuotientMk_def :
    intrinsicBrauerQuotientMk R M P = (properSubgroupTraceSubmodule R M P).mkQ := rfl

@[simp, grind =] lemma intrinsicBrauerQuotientMk_apply (m : fixedPointsSubmodule R M P) :
    intrinsicBrauerQuotientMk R M P m = Submodule.Quotient.mk m := rfl
end FiniteBrauerConstruction

@[simp, grind =] theorem properSubgroupTraceSubmodule_bot :
    properSubgroupTraceSubmodule R M (⊥ : Subgroup G) = ⊥ :=
  eq_bot_iff.mpr (iSup₂_le fun _ hQ ↦ (not_lt_bot hQ).elim)

@[simp, grind =] theorem relativeTraceSumSubmodule_bot :
    relativeTraceSumSubmodule R M (⊥ : Subgroup G) = ⊥ := by
  rw [relativeTraceSumSubmodule_def, properSubgroupTraceSubmodule_bot, Submodule.map_bot]
end BrauerConstruction

end MulAction

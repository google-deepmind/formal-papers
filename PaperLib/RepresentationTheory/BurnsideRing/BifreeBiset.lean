module

public import Mathlib.Algebra.Group.Action.Opposite
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.GroupTheory.Perm.Fin

/-!
# Bifree Bisets and Bouc's Classification

This module formalizes $(T, S)$-bisets, opposite bisets $U^{\mathrm{op}}$, amalgamated biset
products $U \times_S V$, standard transitive bifree bisets $T \times_{(P, \varphi)} S$, twisted
diagonal subgroups $\Delta(P, \varphi) \le T \times S$, and Bouc's classification of transitive
bifree bisets up to $(T, S)$-equivariant bijection.

## Main declarations
- `MulAction.IsLeftFreeBiset`, `MulAction.IsRightFreeBiset`, `MulAction.IsBifreeBiset`,
  `MulAction.IsTransitiveBiset`, `MulAction.bisetProdSMul`, `MulAction.IsBisetEquiv`,
  `MulAction.OppositeBiset`: freeness, transitivity, associated left $(T \times S)$-action,
  equivariant bijections, and opposite bisets.
- `MulAction.AmalgamatedBisetRel`, `MulAction.amalgamatedBisetSetoid`,
  `MulAction.AmalgamatedBiset`, `MulAction.TransitiveBifreeRel`,
  `MulAction.transitiveBifreeSetoid`, `MulAction.TransitiveBifreeBiset`: amalgamated biset
  products and standard transitive bifree bisets.
- `MulAction.bisetPointStabilizer`, `MulAction.twistedDiagonalSubgroup`,
  `MulAction.twistedDiagonalEquiv`, `MulAction.boucSubgroup`, `MulAction.boucHom`,
  `MulAction.boucEquiv`, `MulAction.bouc_classification`, `MulAction.transitiveBifreeConjEquiv`,
  `MulAction.exists_isBisetEquiv_transitiveBifreeBiset_iff`,
  `MulAction.exists_isBisetEquiv_transitiveBifreeBiset_iff_exists_map_conj`: point stabilizers,
  twisted diagonal subgroups, and Bouc's classification theorem.
-/

@[expose] public section

namespace MulAction

section BisetsAndOpposite

variable (T S U : Type*) [Group T] [Group S]

/-- A left $T$-action on $U$ is left-free if $t \cdot u = u \implies t = 1$ for all $t \in T$ and
$u \in U$. -/
def IsLeftFreeBiset [MulAction T U] : Prop := ∀ (t : T) (u : U), t • u = u → t = 1

/-- Definitional equality for `MulAction.IsLeftFreeBiset`. -/
lemma isLeftFreeBiset_def [MulAction T U] :
    IsLeftFreeBiset T U = ∀ (t : T) (u : U), t • u = u → t = 1 := rfl

/-- Characterization of `MulAction.IsLeftFreeBiset` as trivial point stabilizers. -/
@[simp, grind =] lemma isLeftFreeBiset_iff [MulAction T U] :
    IsLeftFreeBiset T U ↔ ∀ (t : T) (u : U), t • u = u → t = 1 := Iff.rfl

variable {T U} in
/-- In a left-free $T$-set $U$, $t_1 \cdot u = t_2 \cdot u \implies t_1 = t_2$. -/
lemma IsLeftFreeBiset.smul_left_cancel [MulAction T U] (hL : IsLeftFreeBiset T U) (u : U)
    {t₁ t₂ : T} (h : t₁ • u = t₂ • u) : t₁ = t₂ :=
  (inv_mul_eq_one.mp (hL (t₂⁻¹ * t₁) u (by rw [mul_smul, h, inv_smul_smul]))).symm

/-- A right $S$-action on $U$ (represented via `MulAction Sᵐᵒᵖ U`) is right-free if
$u \cdot s = u \implies s = 1$ for all $s \in S$ and $u \in U$. -/
def IsRightFreeBiset [MulAction Sᵐᵒᵖ U] : Prop :=
  ∀ (s : S) (u : U), MulOpposite.op s • u = u → s = 1

/-- Definitional equality for `MulAction.IsRightFreeBiset`. -/
lemma isRightFreeBiset_def [MulAction Sᵐᵒᵖ U] :
    IsRightFreeBiset S U = ∀ (s : S) (u : U), MulOpposite.op s • u = u → s = 1 := rfl

/-- Characterization of `MulAction.IsRightFreeBiset` as trivial right point stabilizers. -/
@[simp, grind =] lemma isRightFreeBiset_iff [MulAction Sᵐᵒᵖ U] :
    IsRightFreeBiset S U ↔ ∀ (s : S) (u : U), MulOpposite.op s • u = u → s = 1 := Iff.rfl

variable {S U} in
/-- In a right-free $S$-set $U$, $u \cdot s_1 = u \cdot s_2 \implies s_1 = s_2$. -/
lemma IsRightFreeBiset.smul_right_cancel [MulAction Sᵐᵒᵖ U] (hR : IsRightFreeBiset S U) (u : U)
    {s₁ s₂ : S} (h : MulOpposite.op s₁ • u = MulOpposite.op s₂ • u) : s₁ = s₂ :=
  mul_inv_eq_one.mp <| hR (s₁ * s₂⁻¹) u <| by
    rw [MulOpposite.op_mul, mul_smul, h, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel,
      MulOpposite.op_one, one_smul]

/-- A $(T, S)$-biset $U$ is bifree if it is both left-free under $T$ and right-free under $S$. -/
def IsBifreeBiset [MulAction T U] [MulAction Sᵐᵒᵖ U] : Prop :=
  IsLeftFreeBiset T U ∧ IsRightFreeBiset S U

/-- Definitional equality for `MulAction.IsBifreeBiset`. -/
lemma isBifreeBiset_def [MulAction T U] [MulAction Sᵐᵒᵖ U] :
    IsBifreeBiset T S U = (IsLeftFreeBiset T U ∧ IsRightFreeBiset S U) := rfl

/-- Characterization of `MulAction.IsBifreeBiset` as left-freeness and right-freeness. -/
@[simp, grind =] lemma isBifreeBiset_iff [MulAction T U] [MulAction Sᵐᵒᵖ U] :
    IsBifreeBiset T S U ↔ IsLeftFreeBiset T U ∧ IsRightFreeBiset S U := Iff.rfl

/-- A $(T, S)$-biset $U$ is transitive if $U$ is nonempty and consists of one $(T, S)$-orbit. -/
def IsTransitiveBiset [MulAction T U] [MulAction Sᵐᵒᵖ U] : Prop :=
  Nonempty U ∧ ∀ u₁ u₂ : U, ∃ (t : T) (s : S), t • (MulOpposite.op s • u₁) = u₂

/-- Definitional equality for `MulAction.IsTransitiveBiset`. -/
lemma isTransitiveBiset_def [MulAction T U] [MulAction Sᵐᵒᵖ U] : IsTransitiveBiset T S U =
    (Nonempty U ∧ ∀ u₁ u₂ : U, ∃ (t : T) (s : S), t • (MulOpposite.op s • u₁) = u₂) := rfl

/-- Characterization of `MulAction.IsTransitiveBiset` via nonemptiness and single $(T, S)$-orbit. -/
@[simp, grind =] lemma isTransitiveBiset_iff [MulAction T U] [MulAction Sᵐᵒᵖ U] :
    IsTransitiveBiset T S U ↔
      Nonempty U ∧ ∀ u₁ u₂ : U, ∃ (t : T) (s : S), t • (MulOpposite.op s • u₁) = u₂ := Iff.rfl

section BisetProdSMul

variable {T S U} [MulAction T U] [MulAction Sᵐᵒᵖ U]

/-- The associated left $(T \times S)$-action on a $(T, S)$-biset $U$, given by
$(t, s) \cdot u = t \cdot u \cdot s^{-1}$. -/
def bisetProdSMul (p : T × S) (u : U) : U := p.1 • (MulOpposite.op p.2⁻¹ • u)

/-- Definitional formula for `MulAction.bisetProdSMul`. -/
lemma bisetProdSMul_def (p : T × S) (u : U) :
    bisetProdSMul p u = p.1 • (MulOpposite.op p.2⁻¹ • u) := rfl

/-- Evaluation of `MulAction.bisetProdSMul` on a pair $(t, s) \in T \times S$. -/
@[simp, grind =] lemma bisetProdSMul_apply (t : T) (s : S) (u : U) :
    bisetProdSMul (t, s) u = t • (MulOpposite.op s⁻¹ • u) := rfl

/-- The identity element $(1, 1) \in T \times S$ acts trivially via `MulAction.bisetProdSMul`. -/
@[simp] lemma bisetProdSMul_one (u : U) : bisetProdSMul (1 : T × S) u = u := by
  change (1 : T) • (MulOpposite.op (1 : S)⁻¹ • u) = u; simp

/-- Multiplicativity of the left $(T \times S)$-action `bisetProdSMul` on a $(T, S)$-biset $U$. -/
lemma bisetProdSMul_mul [SMulCommClass T Sᵐᵒᵖ U] (p₁ p₂ : T × S) (u : U) :
    bisetProdSMul (p₁ * p₂) u = bisetProdSMul p₁ (bisetProdSMul p₂ u) := by
  rcases p₁ with ⟨t₁, s₁⟩; rcases p₂ with ⟨t₂, s₂⟩
  simp only [Prod.mk_mul_mk, bisetProdSMul_apply, mul_inv_rev, MulOpposite.op_mul, mul_smul,
    smul_comm]

/-- In a $(T, S)$-biset $U$, $(t, s) \cdot u = u$ if and only if $t \cdot u = u \cdot s$. -/
lemma bisetProdSMul_eq_self_iff [SMulCommClass T Sᵐᵒᵖ U] (t : T) (s : S) (u : U) :
    bisetProdSMul (t, s) u = u ↔ t • u = MulOpposite.op s • u := by
  rw [bisetProdSMul_apply, smul_comm t (MulOpposite.op s⁻¹) u, MulOpposite.op_inv, inv_smul_eq_iff]

end BisetProdSMul

end BisetsAndOpposite

section BisetEquivAndOpposite

variable (T S : Type*) [Group T] [Group S] {U V W : Type*}

/-- A bijection $e : U \xrightarrow{\sim} V$ between $(T, S)$-bisets is a $(T, S)$-biset
isomorphism if it commutes with both the left $T$-action and the right $S$-action. -/
def IsBisetEquiv [MulAction T U] [MulAction Sᵐᵒᵖ U] [MulAction T V] [MulAction Sᵐᵒᵖ V]
    (e : U ≃ V) : Prop :=
  (∀ (t : T) (u : U), e (t • u) = t • e u) ∧
    ∀ (s : S) (u : U), e (MulOpposite.op s • u) = MulOpposite.op s • e u

/-- Definitional equality for `MulAction.IsBisetEquiv`. -/
lemma isBisetEquiv_def [MulAction T U] [MulAction Sᵐᵒᵖ U] [MulAction T V] [MulAction Sᵐᵒᵖ V]
    (e : U ≃ V) : IsBisetEquiv T S e = ((∀ (t : T) (u : U), e (t • u) = t • e u) ∧
      ∀ (s : S) (u : U), e (MulOpposite.op s • u) = MulOpposite.op s • e u) := rfl

/-- Characterization of `MulAction.IsBisetEquiv` via left and right equivariance. -/
@[simp, grind =] lemma isBisetEquiv_iff [MulAction T U] [MulAction Sᵐᵒᵖ U] [MulAction T V]
    [MulAction Sᵐᵒᵖ V] (e : U ≃ V) : IsBisetEquiv T S e ↔
      (∀ (t : T) (u : U), e (t • u) = t • e u) ∧
        ∀ (s : S) (u : U), e (MulOpposite.op s • u) = MulOpposite.op s • e u := Iff.rfl

/-- The identity bijection on a $(T, S)$-biset $U$ is a $(T, S)$-biset isomorphism. -/
lemma IsBisetEquiv.refl (U : Type*) [MulAction T U] [MulAction Sᵐᵒᵖ U] :
    IsBisetEquiv T S (Equiv.refl U) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

section IsBisetEquivTransfer

variable {T S} [MulAction T U] [MulAction Sᵐᵒᵖ U] [MulAction T V] [MulAction Sᵐᵒᵖ V]

/-- The inverse of a $(T, S)$-biset isomorphism is a $(T, S)$-biset isomorphism. -/
lemma IsBisetEquiv.symm {e : U ≃ V} (he : IsBisetEquiv T S e) : IsBisetEquiv T S e.symm :=
  ⟨fun t v ↦ e.injective (by rw [e.apply_symm_apply, he.1, e.apply_symm_apply]),
   fun s v ↦ e.injective (by rw [e.apply_symm_apply, he.2, e.apply_symm_apply])⟩

/-- The composite of two $(T, S)$-biset isomorphisms is a $(T, S)$-biset isomorphism. -/
lemma IsBisetEquiv.trans [MulAction T W] [MulAction Sᵐᵒᵖ W] {e₁ : U ≃ V} {e₂ : V ≃ W}
    (he₁ : IsBisetEquiv T S e₁) (he₂ : IsBisetEquiv T S e₂) : IsBisetEquiv T S (e₁.trans e₂) :=
  ⟨fun t u ↦ by simp [he₁.1, he₂.1], fun s u ↦ by simp [he₁.2, he₂.2]⟩

/-- Left-freeness is invariant under $(T, S)$-biset isomorphisms. -/
lemma IsBisetEquiv.isLeftFreeBiset_iff {e : U ≃ V} (he : IsBisetEquiv T S e) :
    IsLeftFreeBiset T U ↔ IsLeftFreeBiset T V :=
  ⟨fun hL t v hv ↦ hL t (e.symm v) (by rw [← he.symm.1, hv]),
   fun hL t u hu ↦ hL t (e u) (by rw [← he.1, hu])⟩

/-- Right-freeness is invariant under $(T, S)$-biset isomorphisms. -/
lemma IsBisetEquiv.isRightFreeBiset_iff {e : U ≃ V} (he : IsBisetEquiv T S e) :
    IsRightFreeBiset S U ↔ IsRightFreeBiset S V :=
  ⟨fun hR s v hv ↦ hR s (e.symm v) (by rw [← he.symm.2, hv]),
   fun hR s u hu ↦ hR s (e u) (by rw [← he.2, hu])⟩

/-- Bifreeness is invariant under $(T, S)$-biset isomorphisms. -/
lemma IsBisetEquiv.isBifreeBiset_iff {e : U ≃ V} (he : IsBisetEquiv T S e) :
    IsBifreeBiset T S U ↔ IsBifreeBiset T S V := by
  rw [MulAction.isBifreeBiset_iff, MulAction.isBifreeBiset_iff, he.isLeftFreeBiset_iff,
    he.isRightFreeBiset_iff]

/-- Transitivity is invariant under $(T, S)$-biset isomorphisms. -/
lemma IsBisetEquiv.isTransitiveBiset_iff {e : U ≃ V} (he : IsBisetEquiv T S e) :
    IsTransitiveBiset T S U ↔ IsTransitiveBiset T S V :=
  ⟨fun ⟨⟨u₀⟩, htr⟩ ↦ ⟨⟨e u₀⟩, fun v₁ v₂ ↦ by
    obtain ⟨t, s, hts⟩ := htr (e.symm v₁) (e.symm v₂)
    exact ⟨t, s, by simpa [he.1, he.2] using congr_arg e hts⟩⟩,
   fun ⟨⟨v₀⟩, htr⟩ ↦ ⟨⟨e.symm v₀⟩, fun u₁ u₂ ↦ by
    obtain ⟨t, s, hts⟩ := htr (e u₁) (e u₂)
    exact ⟨t, s, by simpa [he.symm.1, he.symm.2] using congr_arg e.symm hts⟩⟩⟩

end IsBisetEquivTransfer

/-- A group $S$ acting on itself by left multiplication is left-free. -/
lemma isLeftFreeBiset_self : IsLeftFreeBiset S S :=
  fun _ u h ↦ by simpa using congr_arg (· * u⁻¹) h

/-- A group $S$ acting on itself by right multiplication is right-free. -/
lemma isRightFreeBiset_self : IsRightFreeBiset S S :=
  fun _ u (h : u * _ = u) ↦ by simpa using congr_arg (u⁻¹ * ·) h

/-- A group $S$ equipped with left and right multiplication is a bifree $(S, S)$-biset. -/
lemma isBifreeBiset_self : IsBifreeBiset S S S := ⟨isLeftFreeBiset_self S, isRightFreeBiset_self S⟩

/-- A group $S$ equipped with left and right multiplication is a transitive $(S, S)$-biset. -/
lemma isTransitiveBiset_self : IsTransitiveBiset S S S :=
  ⟨⟨1⟩, fun u₁ u₂ ↦ ⟨u₂ * u₁⁻¹, 1, by simp⟩⟩

/-- The opposite biset $U^{\mathrm{op}}$ of a $(T, S)$-biset $U$, which is an $(S, T)$-biset with
$s \cdot u^{\mathrm{op}} \cdot t = (t^{-1} \cdot u \cdot s^{-1})^{\mathrm{op}}$. -/
@[ext] structure OppositeBiset (U : Type*) where
  /-- Wrap an element of $U$ into the opposite biset $U^{\mathrm{op}}$. -/
  ofBiset ::
  /-- Extract the underlying element of $U$ from $U^{\mathrm{op}}$. -/
  unop : U

/-- Canonical bijection between `OppositeBiset U` and $U$. -/
def OppositeBiset.equiv (U : Type*) : OppositeBiset U ≃ U :=
  ⟨OppositeBiset.unop, OppositeBiset.ofBiset, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Explicit structure unfolding lemma for `MulAction.OppositeBiset.equiv`. -/
lemma OppositeBiset.equiv_def (U : Type*) :
    OppositeBiset.equiv U = ⟨OppositeBiset.unop, OppositeBiset.ofBiset, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl

/-- Applying `MulAction.OppositeBiset.equiv` extracts the underlying element `u.unop`. -/
@[simp, grind =] lemma OppositeBiset.equiv_apply (u : OppositeBiset U) :
    OppositeBiset.equiv U u = u.unop := rfl

/-- Applying `(MulAction.OppositeBiset.equiv U).symm` wraps an element via `ofBiset`. -/
@[simp, grind =] lemma OppositeBiset.equiv_symm_apply (u : U) :
    (OppositeBiset.equiv U).symm u = OppositeBiset.ofBiset u := rfl

/-- Left $S$-scalar multiplication on `OppositeBiset U`. -/
instance instSMulLeftOppositeBiset [MulAction Sᵐᵒᵖ U] : SMul S (OppositeBiset U) :=
  ⟨fun s u ↦ ⟨MulOpposite.op s⁻¹ • u.unop⟩⟩

/-- Underlying element of left $S$-scalar multiplication on `OppositeBiset U`. -/
@[simp, grind =] lemma OppositeBiset.unop_left_smul [MulAction Sᵐᵒᵖ U]
    (s : S) (u : OppositeBiset U) : (s • u).unop = MulOpposite.op s⁻¹ • u.unop := rfl

/-- Left $S$-action on `OppositeBiset U`. -/
instance instMulActionLeftOppositeBiset [MulAction Sᵐᵒᵖ U] : MulAction S (OppositeBiset U) where
  one_smul u := by ext; simp
  mul_smul s₁ s₂ u := by ext; simp [mul_inv_rev, MulOpposite.op_mul, mul_smul]

/-- Right $T$-scalar multiplication on `OppositeBiset U`. -/
instance instSMulRightOppositeBiset [MulAction T U] : SMul Tᵐᵒᵖ (OppositeBiset U) :=
  ⟨fun t u ↦ ⟨(MulOpposite.unop t)⁻¹ • u.unop⟩⟩

/-- Underlying element of right $T$-scalar multiplication on `OppositeBiset U`. -/
@[simp, grind =] lemma OppositeBiset.unop_right_smul [MulAction T U]
    (t : Tᵐᵒᵖ) (u : OppositeBiset U) : (t • u).unop = (MulOpposite.unop t)⁻¹ • u.unop := rfl

/-- Right $T$-action on `OppositeBiset U`. -/
instance instMulActionRightOppositeBiset [MulAction T U] : MulAction Tᵐᵒᵖ (OppositeBiset U) where
  one_smul u := by ext; simp
  mul_smul t₁ t₂ u := by ext; simp [MulOpposite.unop_mul, mul_inv_rev, mul_smul]

/-- Commutativity of the left $S$-action and right $T$-action on `OppositeBiset U`. -/
instance instSMulCommClassOppositeBiset [MulAction T U] [MulAction Sᵐᵒᵖ U]
    [SMulCommClass T Sᵐᵒᵖ U] : SMulCommClass S Tᵐᵒᵖ (OppositeBiset U) :=
  ⟨fun s t u ↦ by ext; simp [smul_comm]⟩

/-- $U^{\mathrm{op}}$ is left-free over $S$ iff $U$ is right-free over $S$. -/
lemma isLeftFreeBiset_oppositeBiset_iff [MulAction Sᵐᵒᵖ U] :
    IsLeftFreeBiset S (OppositeBiset U) ↔ IsRightFreeBiset S U :=
  ⟨fun hL s u h ↦ inv_eq_one.mp (hL s⁻¹ (OppositeBiset.ofBiset u) (by ext; simpa using h)),
   fun hR s u h ↦ inv_eq_one.mp (hR s⁻¹ u.unop (by simpa using congr_arg OppositeBiset.unop h))⟩

/-- $U^{\mathrm{op}}$ is right-free over $T$ iff $U$ is left-free over $T$. -/
lemma isRightFreeBiset_oppositeBiset_iff [MulAction T U] :
    IsRightFreeBiset T (OppositeBiset U) ↔ IsLeftFreeBiset T U :=
  ⟨fun hR t u h ↦ inv_eq_one.mp (hR t⁻¹ (OppositeBiset.ofBiset u) (by ext; simpa using h)),
   fun hL t u h ↦ inv_eq_one.mp (hL t⁻¹ u.unop (by simpa using congr_arg OppositeBiset.unop h))⟩

/-- $U^{\mathrm{op}}$ is a bifree $(S, T)$-biset iff $U$ is a bifree $(T, S)$-biset. -/
lemma isBifreeBiset_oppositeBiset_iff [MulAction T U] [MulAction Sᵐᵒᵖ U] :
    IsBifreeBiset S T (OppositeBiset U) ↔ IsBifreeBiset T S U := by
  rw [isBifreeBiset_iff, isBifreeBiset_iff, isLeftFreeBiset_oppositeBiset_iff,
    isRightFreeBiset_oppositeBiset_iff, and_comm]

/-- $U^{\mathrm{op}}$ is a transitive $(S, T)$-biset iff $U$ is a transitive $(T, S)$-biset. -/
lemma isTransitiveBiset_oppositeBiset_iff [MulAction T U] [MulAction Sᵐᵒᵖ U]
    [SMulCommClass T Sᵐᵒᵖ U] : IsTransitiveBiset S T (OppositeBiset U) ↔ IsTransitiveBiset T S U :=
  ⟨fun ⟨⟨u₀⟩, htr⟩ ↦ ⟨⟨u₀.unop⟩, fun u₁ u₂ ↦ by
    obtain ⟨s, t, hst⟩ := htr (OppositeBiset.ofBiset u₁) (OppositeBiset.ofBiset u₂)
    exact ⟨t⁻¹, s⁻¹, by simpa [← smul_comm] using congr_arg OppositeBiset.unop hst⟩⟩,
   fun ⟨⟨u₀⟩, htr⟩ ↦ ⟨⟨OppositeBiset.ofBiset u₀⟩, fun u₁ u₂ ↦ by
    obtain ⟨t, s, hts⟩ := htr u₁.unop u₂.unop
    exact ⟨s⁻¹, t⁻¹, by ext; simpa [← smul_comm] using hts⟩⟩⟩

end BisetEquivAndOpposite

section AmalgamatedDefs

variable (S U V : Type*) [Group S] [MulAction Sᵐᵒᵖ U] [MulAction S V]

/-- Equivalence relation on $U \times V$ defining the amalgamated biset product $U \times_S V$:
$(u, v) \sim_S (u', v') \iff \exists s \in S,\, u' = u \cdot s \wedge v' = s^{-1} \cdot v$. -/
def AmalgamatedBisetRel (x y : U × V) : Prop :=
  ∃ s : S, y.1 = MulOpposite.op s • x.1 ∧ y.2 = s⁻¹ • x.2

/-- Definitional equality for `MulAction.AmalgamatedBisetRel`. -/
lemma amalgamatedBisetRel_def (x y : U × V) :
    AmalgamatedBisetRel S U V x y = ∃ s : S, y.1 = MulOpposite.op s • x.1 ∧ y.2 = s⁻¹ • x.2 := rfl

/-- Unfolding equivalence for `MulAction.AmalgamatedBisetRel`. -/
@[simp, grind =] lemma amalgamatedBisetRel_iff (x y : U × V) :
    AmalgamatedBisetRel S U V x y ↔ ∃ s : S, y.1 = MulOpposite.op s • x.1 ∧ y.2 = s⁻¹ • x.2 :=
  Iff.rfl

/-- Setoid on $U \times V$ for the amalgamated biset product $U \times_S V$. -/
def amalgamatedBisetSetoid : Setoid (U × V) where
  r := AmalgamatedBisetRel S U V
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp, by simp⟩
      symm := fun ⟨s, h1, h2⟩ ↦ ⟨s⁻¹, by simp [h1, ← mul_smul], by simp [h2, ← mul_smul]⟩
      trans := fun ⟨s₁, h11, h12⟩ ⟨s₂, h21, h22⟩ ↦
        ⟨s₁ * s₂, by simp [h21, h11, MulOpposite.op_mul, mul_smul],
          by simp [h22, h12, mul_inv_rev, mul_smul]⟩ }

/-- Definitional equality for the relation underlying `MulAction.amalgamatedBisetSetoid`. -/
lemma amalgamatedBisetSetoid_def :
    (amalgamatedBisetSetoid S U V).r = AmalgamatedBisetRel S U V := rfl

/-- The amalgamated biset product $U \times_S V$ of a right $S$-set $U$ and a left $S$-set $V$. -/
def AmalgamatedBiset : Type _ := Quotient (amalgamatedBisetSetoid S U V)

end AmalgamatedDefs

section AmalgamatedBisetProduct

variable {T S R : Type*} [Group T] [Group S] [Group R]

section AmalgamatedActions

variable {U V : Type*} [MulAction Sᵐᵒᵖ U] [MulAction S V]

variable (S) in
/-- The equivalence class $[u, v]_S \in U \times_S V$ of $(u, v) \in U \times V$. -/
def AmalgamatedBiset.mk (u : U) (v : V) : AmalgamatedBiset S U V :=
  Quotient.mk (amalgamatedBisetSetoid S U V) (u, v)

variable (S) in
/-- Definitional formula for `AmalgamatedBiset.mk`. -/
lemma AmalgamatedBiset.mk_def (u : U) (v : V) :
    AmalgamatedBiset.mk S u v = Quotient.mk (amalgamatedBisetSetoid S U V) (u, v) := rfl

/-- Induction principle for `AmalgamatedBiset S U V`. -/
@[elab_as_elim] lemma AmalgamatedBiset.ind {motive : AmalgamatedBiset S U V → Prop}
    (mk : ∀ (u : U) (v : V), motive (AmalgamatedBiset.mk S u v)) (q : AmalgamatedBiset S U V) :
    motive q := Quotient.inductionOn q fun ⟨u, v⟩ ↦ mk u v

/-- Quotient equality characterization in `AmalgamatedBiset S U V`. -/
@[simp, grind =] lemma AmalgamatedBiset.mk_eq_mk_iff (u u' : U) (v v' : V) :
    AmalgamatedBiset.mk S u v = AmalgamatedBiset.mk S u' v' ↔
      ∃ s : S, u' = MulOpposite.op s • u ∧ v' = s⁻¹ • v := Quotient.eq

/-- Induced left $T$-scalar multiplication on `AmalgamatedBiset S U V`. -/
instance instSMulLeftAmalgamatedBiset [MulAction T U] [SMulCommClass T Sᵐᵒᵖ U] :
    SMul T (AmalgamatedBiset S U V) :=
  ⟨fun t ↦ Quotient.map (fun x ↦ (t • x.1, x.2)) fun _ _ ⟨s, hy1, hy2⟩ ↦
    ⟨s, by rw [hy1, smul_comm], hy2⟩⟩

/-- Left action of $t \in T$ on $[u, v]_S \in U \times_S V$ acts on the first coordinate. -/
@[simp, grind =] lemma AmalgamatedBiset.left_smul_mk [MulAction T U] [SMulCommClass T Sᵐᵒᵖ U]
    (t : T) (u : U) (v : V) :
    t • AmalgamatedBiset.mk S u v = AmalgamatedBiset.mk S (t • u) v := rfl

/-- Induced left $T$-action on `AmalgamatedBiset S U V`. -/
instance instMulActionLeftAmalgamatedBiset [MulAction T U] [SMulCommClass T Sᵐᵒᵖ U] :
    MulAction T (AmalgamatedBiset S U V) where
  one_smul q :=
    Quotient.inductionOn q fun x ↦ congr_arg (AmalgamatedBiset.mk S · x.2) (one_smul T x.1)
  mul_smul t₁ t₂ q :=
    Quotient.inductionOn q fun x ↦ congr_arg (AmalgamatedBiset.mk S · x.2) (mul_smul t₁ t₂ x.1)

/-- Induced right $R$-scalar multiplication on `AmalgamatedBiset S U V`. -/
instance instSMulRightAmalgamatedBiset [MulAction Rᵐᵒᵖ V] [SMulCommClass S Rᵐᵒᵖ V] :
    SMul Rᵐᵒᵖ (AmalgamatedBiset S U V) :=
  ⟨fun r ↦ Quotient.map (fun x ↦ (x.1, r • x.2)) fun _ _ ⟨s, hy1, hy2⟩ ↦
    ⟨s, hy1, by rw [hy2, ← smul_comm]⟩⟩

/-- Right action of $r \in R^{\mathrm{op}}$ on $[u, v]_S \in U \times_S V$ acts on the second
coordinate. -/
@[simp, grind =] lemma AmalgamatedBiset.right_smul_mk [MulAction Rᵐᵒᵖ V] [SMulCommClass S Rᵐᵒᵖ V]
    (r : Rᵐᵒᵖ) (u : U) (v : V) :
    r • AmalgamatedBiset.mk S u v = AmalgamatedBiset.mk S u (r • v) := rfl

/-- Induced right $R$-action on `AmalgamatedBiset S U V`. -/
instance instMulActionRightAmalgamatedBiset [MulAction Rᵐᵒᵖ V] [SMulCommClass S Rᵐᵒᵖ V] :
    MulAction Rᵐᵒᵖ (AmalgamatedBiset S U V) where
  one_smul q :=
    Quotient.inductionOn q fun x ↦ congr_arg (AmalgamatedBiset.mk S x.1) (one_smul Rᵐᵒᵖ x.2)
  mul_smul r₁ r₂ q :=
    Quotient.inductionOn q fun x ↦ congr_arg (AmalgamatedBiset.mk S x.1) (mul_smul r₁ r₂ x.2)

/-- Commutativity of the left $T$-action and right $R$-action on `AmalgamatedBiset S U V`. -/
instance instSMulCommClassAmalgamatedBiset [MulAction T U] [SMulCommClass T Sᵐᵒᵖ U]
    [MulAction Rᵐᵒᵖ V] [SMulCommClass S Rᵐᵒᵖ V] : SMulCommClass T Rᵐᵒᵖ (AmalgamatedBiset S U V) :=
  ⟨fun _ _ q ↦ Quotient.inductionOn q fun _ ↦ rfl⟩

/-- If $U$ is left-free over $T$ and $V$ is left-free over $S$, then $U \times_S V$ is left-free
over $T$. -/
theorem isLeftFreeBiset_amalgamatedBiset [MulAction T U] [SMulCommClass T Sᵐᵒᵖ U]
    (hLU : IsLeftFreeBiset T U) (hLV : IsLeftFreeBiset S V) :
    IsLeftFreeBiset T (AmalgamatedBiset S U V) := fun t ↦
  AmalgamatedBiset.ind fun u v h ↦ by
    rw [AmalgamatedBiset.left_smul_mk, AmalgamatedBiset.mk_eq_mk_iff] at h
    rcases h with ⟨s, hu, hv⟩
    rw [inv_eq_one.mp (hLV s⁻¹ v hv.symm), MulOpposite.op_one, one_smul] at hu
    exact hLU t u hu.symm

/-- If $U$ is right-free over $S$ and $V$ is right-free over $R$, then $U \times_S V$ is right-free
over $R$. -/
theorem isRightFreeBiset_amalgamatedBiset [MulAction Rᵐᵒᵖ V] [SMulCommClass S Rᵐᵒᵖ V]
    (hRU : IsRightFreeBiset S U) (hRV : IsRightFreeBiset R V) :
    IsRightFreeBiset R (AmalgamatedBiset S U V) := fun r ↦
  AmalgamatedBiset.ind fun u v h ↦ by
    rw [AmalgamatedBiset.right_smul_mk, AmalgamatedBiset.mk_eq_mk_iff] at h
    rcases h with ⟨s, hu, hv⟩
    rw [hRU s u hu.symm, inv_one, one_smul] at hv; exact hRV r v hv.symm

/-- The amalgamated product $U \times_S V$ of a bifree $(T, S)$-biset $U$ and a bifree
$(S, R)$-biset $V$ is a bifree $(T, R)$-biset. -/
theorem isBifreeBiset_amalgamatedBiset [MulAction T U] [SMulCommClass T Sᵐᵒᵖ U]
    [MulAction Rᵐᵒᵖ V] [SMulCommClass S Rᵐᵒᵖ V] (hBU : IsBifreeBiset T S U)
    (hBV : IsBifreeBiset S R V) : IsBifreeBiset T R (AmalgamatedBiset S U V) :=
  ⟨isLeftFreeBiset_amalgamatedBiset hBU.1 hBV.1, isRightFreeBiset_amalgamatedBiset hBU.2 hBV.2⟩

end AmalgamatedActions

end AmalgamatedBisetProduct

section StandardTransitiveBifreeBiset

variable {T S : Type*} [Group T] [Group S]

/-- Equivalence relation on $T \times S$ defining $T \times_{(P, \varphi)} S$. -/
def TransitiveBifreeRel (P : Subgroup S) (φ : P →* T) (x y : T × S) : Prop :=
  ∃ u : P, y.1 = x.1 * φ u ∧ y.2 = u.val⁻¹ * x.2

/-- Definitional equality for `MulAction.TransitiveBifreeRel`. -/
lemma transitiveBifreeRel_def (P : Subgroup S) (φ : P →* T) (x y : T × S) :
    TransitiveBifreeRel P φ x y = ∃ u : P, y.1 = x.1 * φ u ∧ y.2 = u.val⁻¹ * x.2 := rfl

/-- Unfolding equivalence for `MulAction.TransitiveBifreeRel`. -/
@[simp, grind =] lemma transitiveBifreeRel_iff (P : Subgroup S) (φ : P →* T) (x y : T × S) :
    TransitiveBifreeRel P φ x y ↔ ∃ u : P, y.1 = x.1 * φ u ∧ y.2 = u.val⁻¹ * x.2 := Iff.rfl

/-- The `Setoid` on $T \times S$ associated to $(P, \varphi)$. -/
def transitiveBifreeSetoid (P : Subgroup S) (φ : P →* T) : Setoid (T × S) where
  r := TransitiveBifreeRel P φ
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp, by simp⟩
      symm := fun ⟨u, hy1, hy2⟩ ↦ ⟨u⁻¹, by simp [hy1, mul_assoc], by simp [hy2]⟩
      trans := fun ⟨u₁, hy1, hy2⟩ ⟨u₂, hz1, hz2⟩ ↦
        ⟨u₁ * u₂, by simp [hz1, hy1, mul_assoc], by simp [hz2, hy2, mul_assoc]⟩ }

/-- Definitional equality for the relation underlying `MulAction.transitiveBifreeSetoid`. -/
lemma transitiveBifreeSetoid_def (P : Subgroup S) (φ : P →* T) :
    (transitiveBifreeSetoid P φ).r = TransitiveBifreeRel P φ := rfl

/-- The standard transitive $(T, S)$-biset $T \times_{(P, \varphi)} S$ associated to a subgroup
$P \le S$ and a group homomorphism $\varphi : P \to^* T$. -/
def TransitiveBifreeBiset (P : Subgroup S) (φ : P →* T) : Type _ :=
  Quotient (transitiveBifreeSetoid P φ)

/-- The equivalence class $[a, b] \in T \times_{(P, \varphi)} S$ of $(a, b) \in T \times S$. -/
def TransitiveBifreeBiset.mk (P : Subgroup S) (φ : P →* T) (a : T) (b : S) :
    TransitiveBifreeBiset P φ := Quotient.mk (transitiveBifreeSetoid P φ) (a, b)

/-- Definitional formula for `TransitiveBifreeBiset.mk`. -/
lemma TransitiveBifreeBiset.mk_def (P : Subgroup S) (φ : P →* T) (a : T) (b : S) :
    TransitiveBifreeBiset.mk P φ a b = Quotient.mk (transitiveBifreeSetoid P φ) (a, b) := rfl

/-- Induction principle for `TransitiveBifreeBiset P φ`. -/
@[elab_as_elim] lemma TransitiveBifreeBiset.ind {P : Subgroup S} {φ : P →* T}
    {motive : TransitiveBifreeBiset P φ → Prop}
    (mk : ∀ (a : T) (b : S), motive (TransitiveBifreeBiset.mk P φ a b))
    (q : TransitiveBifreeBiset P φ) : motive q := Quotient.inductionOn q fun ⟨a, b⟩ ↦ mk a b

/-- Quotient equality characterization in `TransitiveBifreeBiset P φ`. -/
@[simp, grind =] lemma TransitiveBifreeBiset.mk_eq_mk_iff (P : Subgroup S) (φ : P →* T)
    (a a' : T) (b b' : S) : TransitiveBifreeBiset.mk P φ a b = TransitiveBifreeBiset.mk P φ a' b' ↔
      ∃ u : P, a' = a * φ u ∧ b' = u.val⁻¹ * b := Quotient.eq

/-- Left $T$-scalar multiplication on `TransitiveBifreeBiset P φ`. -/
instance instSMulLeftTransitiveBifreeBiset (P : Subgroup S) (φ : P →* T) :
    SMul T (TransitiveBifreeBiset P φ) :=
  ⟨fun t ↦ Quotient.map (fun x ↦ (t * x.1, x.2)) fun _ _ ⟨u, hy1, hy2⟩ ↦
    ⟨u, by simp [hy1, mul_assoc], hy2⟩⟩

/-- Left action of $t \in T$ on $[a, b] \in T \times_{(P, \varphi)} S$ yields $[t a, b]$. -/
@[simp, grind =] lemma TransitiveBifreeBiset.left_smul_mk (P : Subgroup S) (φ : P →* T)
    (t a : T) (b : S) :
    t • TransitiveBifreeBiset.mk P φ a b = TransitiveBifreeBiset.mk P φ (t * a) b := rfl

/-- Left $T$-action on `TransitiveBifreeBiset P φ`. -/
instance instMulActionLeftTransitiveBifreeBiset (P : Subgroup S) (φ : P →* T) :
    MulAction T (TransitiveBifreeBiset P φ) where
  one_smul q :=
    Quotient.inductionOn q fun x ↦ congr_arg (TransitiveBifreeBiset.mk P φ · x.2) (one_mul x.1)
  mul_smul t₁ t₂ q := Quotient.inductionOn q fun x ↦
    congr_arg (TransitiveBifreeBiset.mk P φ · x.2) (mul_assoc t₁ t₂ x.1)

/-- Right $S$-scalar multiplication on `TransitiveBifreeBiset P φ`. -/
instance instSMulRightTransitiveBifreeBiset (P : Subgroup S) (φ : P →* T) :
    SMul Sᵐᵒᵖ (TransitiveBifreeBiset P φ) :=
  ⟨fun s ↦ Quotient.map (fun x ↦ (x.1, x.2 * MulOpposite.unop s)) fun _ _ ⟨u, hy1, hy2⟩ ↦
    ⟨u, hy1, by simp [hy2, mul_assoc]⟩⟩

/-- Right action of $s \in S^{\mathrm{op}}$ on $[a, b] \in T \times_{(P, \varphi)} S$ yields
$[a, b s.\mathrm{unop}]$. -/
@[simp, grind =] lemma TransitiveBifreeBiset.right_smul_mk (P : Subgroup S) (φ : P →* T)
    (s : Sᵐᵒᵖ) (a : T) (b : S) : s • TransitiveBifreeBiset.mk P φ a b =
      TransitiveBifreeBiset.mk P φ a (b * MulOpposite.unop s) := rfl

/-- Right $S$-action on `TransitiveBifreeBiset P φ`. -/
instance instMulActionRightTransitiveBifreeBiset (P : Subgroup S) (φ : P →* T) :
    MulAction Sᵐᵒᵖ (TransitiveBifreeBiset P φ) where
  one_smul q :=
    Quotient.inductionOn q fun x ↦ congr_arg (TransitiveBifreeBiset.mk P φ x.1) (mul_one x.2)
  mul_smul s₁ s₂ q := Quotient.inductionOn q fun x ↦
    congr_arg (TransitiveBifreeBiset.mk P φ x.1)
      (mul_assoc x.2 (MulOpposite.unop s₂) (MulOpposite.unop s₁)).symm

/-- Commutativity of the left $T$-action and right $S$-action on `TransitiveBifreeBiset P φ`. -/
instance instSMulCommClassTransitiveBifreeBiset (P : Subgroup S) (φ : P →* T) :
    SMulCommClass T Sᵐᵒᵖ (TransitiveBifreeBiset P φ) :=
  ⟨fun _ _ q ↦ Quotient.inductionOn q fun _ ↦ rfl⟩

/-- The standard biset $T \times_{(P, \varphi)} S$ is left-free over $T$. -/
lemma isLeftFreeBiset_transitiveBifreeBiset (P : Subgroup S) (φ : P →* T) :
    IsLeftFreeBiset T (TransitiveBifreeBiset P φ) := fun t ↦
  TransitiveBifreeBiset.ind fun x₁ x₂ h ↦ by
    rcases (TransitiveBifreeBiset.mk_eq_mk_iff P φ (t * x₁) x₁ x₂ x₂).mp h with ⟨u, ha, hb⟩
    have hu : u = 1 := Subtype.ext (inv_eq_one.mp (by simpa using congr_arg (· * x₂⁻¹) hb.symm))
    rw [hu, map_one, mul_one] at ha; simpa using congr_arg (· * x₁⁻¹) ha.symm

/-- When $\varphi : P \to^* T$ is injective, $T \times_{(P, \varphi)} S$ is right-free over $S$. -/
lemma isRightFreeBiset_transitiveBifreeBiset (P : Subgroup S) {φ : P →* T}
    (hφ : Function.Injective φ) : IsRightFreeBiset S (TransitiveBifreeBiset P φ) := fun s ↦
  TransitiveBifreeBiset.ind fun x₁ x₂ h ↦ by
    rcases (TransitiveBifreeBiset.mk_eq_mk_iff P φ x₁ x₁ (x₂ * s) x₂).mp h with ⟨u, ha, hb⟩
    have hφu : φ u = 1 := by simpa [mul_assoc] using congr_arg (x₁⁻¹ * ·) ha.symm
    rw [hφ (hφu.trans (map_one φ).symm), OneMemClass.coe_one, inv_one, one_mul] at hb
    simpa using congr_arg (x₂⁻¹ * ·) hb.symm

/-- When $\varphi : P \to^* T$ is injective, $T \times_{(P, \varphi)} S$ is a bifree
$(T, S)$-biset. -/
lemma isBifreeBiset_transitiveBifreeBiset (P : Subgroup S) {φ : P →* T}
    (hφ : Function.Injective φ) : IsBifreeBiset T S (TransitiveBifreeBiset P φ) :=
  ⟨isLeftFreeBiset_transitiveBifreeBiset P φ, isRightFreeBiset_transitiveBifreeBiset P hφ⟩

/-- The standard $(T, S)$-biset $T \times_{(P, \varphi)} S$ is bifree if and only if
$\varphi : P \to^* T$ is injective. -/
theorem isBifreeBiset_transitiveBifreeBiset_iff (P : Subgroup S) (φ : P →* T) :
    IsBifreeBiset T S (TransitiveBifreeBiset P φ) ↔ Function.Injective φ := by
  refine ⟨fun h u₁ u₂ hu ↦ ?_, fun hφ ↦ isBifreeBiset_transitiveBifreeBiset P hφ⟩
  have hfix : MulOpposite.op (u₁.val⁻¹ * u₂.val) • TransitiveBifreeBiset.mk P φ 1 1 =
      TransitiveBifreeBiset.mk P φ 1 1 := by
    rw [TransitiveBifreeBiset.right_smul_mk, MulOpposite.unop_op, one_mul,
      TransitiveBifreeBiset.mk_eq_mk_iff]
    exact ⟨u₁⁻¹ * u₂, by simp [map_mul, map_inv, hu], by simp⟩
  exact Subtype.ext (inv_mul_eq_one.mp (h.2 (u₁.val⁻¹ * u₂.val) _ hfix))

/-- For any $P \le S$ and $\varphi : P \to^* T$, $T \times_{(P, \varphi)} S$ is transitive. -/
lemma isTransitiveBiset_transitiveBifreeBiset (P : Subgroup S) (φ : P →* T) :
    IsTransitiveBiset T S (TransitiveBifreeBiset P φ) :=
  ⟨⟨TransitiveBifreeBiset.mk P φ 1 1⟩, fun q₁ q₂ ↦
    TransitiveBifreeBiset.ind (fun x₁ y₁ ↦ TransitiveBifreeBiset.ind
      (fun x₂ y₂ ↦ ⟨x₂ * x₁⁻¹, y₁⁻¹ * y₂, by simp [mul_assoc]⟩) q₂) q₁⟩

end StandardTransitiveBifreeBiset

section TwistedDiagonalAndBoucClassification

variable (T S : Type*) [Group T] [Group S] {U : Type*}
  [MulAction T U] [MulAction Sᵐᵒᵖ U] [SMulCommClass T Sᵐᵒᵖ U]

/-- The point stabilizer $\mathrm{Stab}_{T \times S}(u) = \{(t, s) \in T \times S \mid
t \cdot u \cdot s^{-1} = u\}$ of a point $u$ in a $(T, S)$-biset $U$. -/
def bisetPointStabilizer (u : U) : Subgroup (T × S) where
  carrier := {p : T × S | bisetProdSMul p u = u}
  one_mem' := bisetProdSMul_one u
  mul_mem' {p₁ p₂} hp₁ hp₂ := by
    simp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢; rw [bisetProdSMul_mul, hp₂, hp₁]
  inv_mem' {p} hp := by
    simp only [Set.mem_ofPred_eq] at hp ⊢
    have h1 : bisetProdSMul p⁻¹ (bisetProdSMul p u) = bisetProdSMul p⁻¹ u := by rw [hp]
    rwa [← bisetProdSMul_mul, inv_mul_cancel, bisetProdSMul_one, eq_comm] at h1

/-- Carrier formula for `MulAction.bisetPointStabilizer`. -/
lemma bisetPointStabilizer_def (u : U) :
    (bisetPointStabilizer T S u : Set (T × S)) = {p : T × S | bisetProdSMul p u = u} := rfl

/-- Membership characterization for `MulAction.bisetPointStabilizer`. -/
@[simp, grind =] lemma mem_bisetPointStabilizer_iff (u : U) (p : T × S) :
    p ∈ bisetPointStabilizer T S u ↔ bisetProdSMul p u = u := Iff.rfl

variable {T S}

/-- The twisted diagonal subgroup $\Delta(P, \varphi) = \{(\varphi(u), u) \mid u \in P\} \le
T \times S$ associated to $P \le S$ and $\varphi : P \to^* T$. -/
def twistedDiagonalSubgroup (P : Subgroup S) (φ : P →* T) : Subgroup (T × S) where
  carrier := {p : T × S | ∃ u : P, p.1 = φ u ∧ p.2 = u.val}
  one_mem' := ⟨1, by simp, by simp⟩
  mul_mem' := fun ⟨u₁, h11, h12⟩ ⟨u₂, h21, h22⟩ ↦
    ⟨u₁ * u₂, by simp [h11, h21], by simp [h12, h22]⟩
  inv_mem' := fun ⟨u, h1, h2⟩ ↦ ⟨u⁻¹, by simp [h1], by simp [h2]⟩

/-- Carrier formula for `MulAction.twistedDiagonalSubgroup`. -/
lemma twistedDiagonalSubgroup_def (P : Subgroup S) (φ : P →* T) :
    (twistedDiagonalSubgroup P φ : Set (T × S)) =
      {p : T × S | ∃ u : P, p.1 = φ u ∧ p.2 = u.val} := rfl

/-- Membership characterization for `MulAction.twistedDiagonalSubgroup`. -/
@[simp, grind =] lemma mem_twistedDiagonalSubgroup_iff (P : Subgroup S) (φ : P →* T) (p : T × S) :
    p ∈ twistedDiagonalSubgroup P φ ↔ ∃ u : P, p.1 = φ u ∧ p.2 = u.val := Iff.rfl

/-- Canonical multiplicative isomorphism $P \simeq^* \Delta(P, \varphi)$. -/
def twistedDiagonalEquiv (P : Subgroup S) (φ : P →* T) : P ≃* twistedDiagonalSubgroup P φ where
  toFun u := ⟨(φ u, u.val), ⟨u, rfl, rfl⟩⟩
  invFun p := ⟨p.val.2, by rcases p.property with ⟨u, _, hu2⟩; rw [hu2]; exact u.property⟩
  left_inv _ := by ext; rfl
  right_inv := fun ⟨⟨t, s⟩, ⟨u, ht, hs⟩⟩ ↦ by
    dsimp only at ht hs; have hu : (⟨s, hs ▸ u.property⟩ : P) = u := Subtype.ext hs
    ext; · dsimp only; rw [hu, ht]
    · rfl
  map_mul' _ _ := by ext <;> simp

/-- Definitional formula for `MulAction.twistedDiagonalEquiv`. -/
lemma twistedDiagonalEquiv_def (P : Subgroup S) (φ : P →* T) (u : P) :
    twistedDiagonalEquiv P φ u = ⟨(φ u, u.val), ⟨u, rfl, rfl⟩⟩ := rfl

/-- Coercing `twistedDiagonalEquiv P φ u` to $T \times S$ gives $(\varphi(u), u)$. -/
@[simp, grind =] lemma coe_twistedDiagonalEquiv_apply (P : Subgroup S) (φ : P →* T) (u : P) :
    (twistedDiagonalEquiv P φ u : T × S) = (φ u, u.val) := rfl

/-- Applying the inverse of `twistedDiagonalEquiv P φ` projects to the second coordinate in $S$. -/
@[simp, grind =] lemma twistedDiagonalEquiv_symm_apply (P : Subgroup S) (φ : P →* T)
    (p : twistedDiagonalSubgroup P φ) : ((twistedDiagonalEquiv P φ).symm p : S) = p.val.2 := rfl

/-- The cardinality of $\Delta(P, \varphi)$ equals $|P|$. -/
theorem card_twistedDiagonalSubgroup (P : Subgroup S) (φ : P →* T) :
    Nat.card (twistedDiagonalSubgroup P φ) = Nat.card P :=
  Nat.card_congr (twistedDiagonalEquiv P φ).symm.toEquiv

/-- $[t_1, s_1] = [t_2, s_2]$ in $T \times_{(P, \varphi)} S \iff
(t_1^{-1} t_2, s_1 s_2^{-1}) \in \Delta(P, \varphi)$. -/
theorem mk_eq_mk_iff_mem_twistedDiagonalSubgroup (P : Subgroup S) (φ : P →* T)
    (t₁ t₂ : T) (s₁ s₂ : S) :
    TransitiveBifreeBiset.mk P φ t₁ s₁ = TransitiveBifreeBiset.mk P φ t₂ s₂ ↔
      (t₁⁻¹ * t₂, s₁ * s₂⁻¹) ∈ twistedDiagonalSubgroup P φ := by
  rw [TransitiveBifreeBiset.mk_eq_mk_iff, mem_twistedDiagonalSubgroup_iff]
  exact exists_congr fun _ ↦ and_congr
    ⟨fun h ↦ by rw [h, inv_mul_cancel_left], fun h ↦ by rw [← h, mul_inv_cancel_left]⟩
    ⟨fun h ↦ by rw [h]; group, fun h ↦ by rw [← h]; group⟩

/-- The point stabilizer in $T \times S$ of $[1, 1] \in T \times_{(P, \varphi)} S$ is
$\Delta(P, \varphi)$. -/
theorem bisetPointStabilizer_mk_one_one (P : Subgroup S) (φ : P →* T) :
    bisetPointStabilizer T S (TransitiveBifreeBiset.mk P φ 1 1) = twistedDiagonalSubgroup P φ := by
  ext ⟨t, s⟩
  rw [mem_bisetPointStabilizer_iff, bisetProdSMul_apply,
    TransitiveBifreeBiset.right_smul_mk, TransitiveBifreeBiset.left_smul_mk,
    MulOpposite.unop_op, mul_one, one_mul, mk_eq_mk_iff_mem_twistedDiagonalSubgroup, mul_one,
    inv_one, mul_one]
  exact Subgroup.inv_mem_iff (x := (t, s)) (twistedDiagonalSubgroup P φ)

/-- $(t, s) \in T \times S$ stabilizes $[a, b] \in T \times_{(P, \varphi)} S \iff
(a^{-1} t a, b s b^{-1}) \in \Delta(P, \varphi)$. -/
theorem mem_bisetPointStabilizer_mk_iff (P : Subgroup S) (φ : P →* T) (a : T) (b : S) (p : T × S) :
    p ∈ bisetPointStabilizer T S (TransitiveBifreeBiset.mk P φ a b) ↔
      (a⁻¹ * p.1 * a, b * p.2 * b⁻¹) ∈ twistedDiagonalSubgroup P φ := by
  rcases p with ⟨t, s⟩
  rw [mem_bisetPointStabilizer_iff, bisetProdSMul_apply, TransitiveBifreeBiset.right_smul_mk,
    TransitiveBifreeBiset.left_smul_mk, MulOpposite.unop_op, eq_comm,
    mk_eq_mk_iff_mem_twistedDiagonalSubgroup]
  rw [show a⁻¹ * (t * a) = a⁻¹ * t * a by group, show b * (b * s⁻¹)⁻¹ = b * s * b⁻¹ by group]

variable (T S) in
/-- For a $(T, S)$-biset $U$ and basepoint $u_0 \in U$, the stabilizer projection subgroup
$P_{u_0} = \{s \in S \mid \exists t \in T,\, u_0 \cdot s = t \cdot u_0\} \le S$. -/
def boucSubgroup (u₀ : U) : Subgroup S where
  carrier := {s : S | ∃ t : T, MulOpposite.op s • u₀ = t • u₀}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := fun ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦
    ⟨t₁ * t₂, by rw [MulOpposite.op_mul, mul_smul, ht₁, ← smul_comm, ht₂, mul_smul]⟩
  inv_mem' := by
    rintro s ⟨t, ht⟩; refine ⟨t⁻¹, ?_⟩
    have h1 : t⁻¹ • (MulOpposite.op s⁻¹ • (MulOpposite.op s • u₀)) =
        t⁻¹ • (MulOpposite.op s⁻¹ • (t • u₀)) := by rw [ht]
    rwa [← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul,
      ← smul_comm t (MulOpposite.op s⁻¹) u₀, inv_smul_smul, eq_comm] at h1

variable (T S) in
/-- Carrier formula for `MulAction.boucSubgroup`. -/
lemma boucSubgroup_def (u₀ : U) :
    (boucSubgroup T S u₀ : Set S) = {s : S | ∃ t : T, MulOpposite.op s • u₀ = t • u₀} := rfl

variable (T S) in
/-- Membership characterization for `MulAction.boucSubgroup`. -/
@[simp, grind =] lemma mem_boucSubgroup_iff (u₀ : U) (s : S) :
    s ∈ boucSubgroup T S u₀ ↔ ∃ t : T, MulOpposite.op s • u₀ = t • u₀ := Iff.rfl

variable (S) in
/-- When $U$ is left-free, the connecting homomorphism $\varphi_{u_0} : P_{u_0} \to^* T$ uniquely
determined by $u_0 \cdot s = \varphi_{u_0}(s) \cdot u_0$ for all $s \in P_{u_0}$. -/
noncomputable def boucHom (hL : IsLeftFreeBiset T U) (u₀ : U) : boucSubgroup T S u₀ →* T where
  toFun s := Classical.choose ((mem_boucSubgroup_iff T S u₀ s.val).mp s.property)
  map_one' := by
    let t₁ := Classical.choose ((mem_boucSubgroup_iff T S u₀ (1 : boucSubgroup T S u₀).val).mp
      (1 : boucSubgroup T S u₀).property)
    have h : MulOpposite.op (1 : boucSubgroup T S u₀).val • u₀ = t₁ • u₀ :=
      Classical.choose_spec ((mem_boucSubgroup_iff T S u₀ (1 : boucSubgroup T S u₀).val).mp
        (1 : boucSubgroup T S u₀).property)
    rw [Subgroup.coe_one, MulOpposite.op_one, one_smul] at h; exact hL t₁ u₀ h.symm
  map_mul' s₁ s₂ := by
    let t₁ := Classical.choose ((mem_boucSubgroup_iff T S u₀ s₁.val).mp s₁.property)
    let t₂ := Classical.choose ((mem_boucSubgroup_iff T S u₀ s₂.val).mp s₂.property)
    let t₁₂ := Classical.choose ((mem_boucSubgroup_iff T S u₀ (s₁ * s₂).val).mp (s₁ * s₂).property)
    have h₁ : MulOpposite.op s₁.val • u₀ = t₁ • u₀ :=
      Classical.choose_spec ((mem_boucSubgroup_iff T S u₀ s₁.val).mp s₁.property)
    have h₂ : MulOpposite.op s₂.val • u₀ = t₂ • u₀ :=
      Classical.choose_spec ((mem_boucSubgroup_iff T S u₀ s₂.val).mp s₂.property)
    have h₁₂ : MulOpposite.op (s₁ * s₂).val • u₀ = t₁₂ • u₀ :=
      Classical.choose_spec ((mem_boucSubgroup_iff T S u₀ (s₁ * s₂).val).mp (s₁ * s₂).property)
    have hmul : MulOpposite.op (s₁ * s₂).val • u₀ = (t₁ * t₂) • u₀ := by
      rw [Subgroup.coe_mul, MulOpposite.op_mul, mul_smul, h₁, ← smul_comm, h₂, mul_smul]
    rw [h₁₂] at hmul; exact IsLeftFreeBiset.smul_left_cancel hL u₀ hmul

variable (S) in
/-- Definitional formula for `MulAction.boucHom` via `Classical.choose`. -/
lemma boucHom_def (hL : IsLeftFreeBiset T U) (u₀ : U) (s : boucSubgroup T S u₀) :
    boucHom S hL u₀ s = Classical.choose ((mem_boucSubgroup_iff T S u₀ s.val).mp s.property) := rfl

variable (S) in
/-- Defining equivariance relation $u_0 \cdot s = \varphi_{u_0}(s) \cdot u_0$ for `boucHom`. -/
@[simp, grind =] lemma boucHom_spec (hL : IsLeftFreeBiset T U) (u₀ : U) (s : boucSubgroup T S u₀) :
    boucHom S hL u₀ s • u₀ = MulOpposite.op s.val • u₀ :=
  (Classical.choose_spec ((mem_boucSubgroup_iff T S u₀ s.val).mp s.property)).symm

variable (S) in
/-- For a left-free $(T, S)$-biset $U$, $\varphi_{u_0}(s) = t$ if and only if
$u_0 \cdot s = t \cdot u_0$. -/
lemma boucHom_eq_iff (hL : IsLeftFreeBiset T U) (u₀ : U) (s : boucSubgroup T S u₀) (t : T) :
    boucHom S hL u₀ s = t ↔ MulOpposite.op s.val • u₀ = t • u₀ :=
  ⟨by rintro rfl; exact (boucHom_spec S hL u₀ s).symm,
   fun ht ↦ IsLeftFreeBiset.smul_left_cancel hL u₀ ((boucHom_spec S hL u₀ s).trans ht)⟩

variable (S) in
/-- When $U$ is both left-free and right-free, `boucHom` is injective. -/
lemma injective_boucHom (hL : IsLeftFreeBiset T U) (hR : IsRightFreeBiset S U) (u₀ : U) :
    Function.Injective (boucHom S hL u₀) := fun s₁ s₂ h ↦ Subtype.ext <|
  IsRightFreeBiset.smul_right_cancel hR u₀ <|
    (boucHom_spec S hL u₀ s₁).symm.trans ((congr_arg (· • u₀) h).trans (boucHom_spec S hL u₀ s₂))

/-- Canonical bijection $T \times_{(P_{u_0}, \varphi_{u_0})} S \xrightarrow{\sim} U$ sending
$[t, s]$ to $t \cdot u_0 \cdot s$ for a transitive bifree $(T, S)$-biset $U$. -/
noncomputable def boucEquiv (hB : IsBifreeBiset T S U) (hTr : IsTransitiveBiset T S U) (u₀ : U) :
    TransitiveBifreeBiset (boucSubgroup T S u₀) (boucHom S hB.1 u₀) ≃ U :=
  Equiv.ofBijective
    (Quotient.lift (fun p : T × S ↦ p.1 • (MulOpposite.op p.2 • u₀)) fun x y ⟨u, hy1, hy2⟩ ↦ by
      have hu_inv : boucHom S hB.1 u₀ u • (MulOpposite.op u.val⁻¹ • u₀) = u₀ := by
        rw [smul_comm (boucHom S hB.1 u₀ u) (MulOpposite.op u.val⁻¹) u₀, boucHom_spec,
          ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]
      rw [hy1, hy2, MulOpposite.op_mul, mul_smul, mul_smul,
        smul_comm (boucHom S hB.1 u₀ u) (MulOpposite.op x.2), hu_inv])
    ⟨TransitiveBifreeBiset.ind fun a₁ b₁ ↦ TransitiveBifreeBiset.ind fun a₂ b₂ h ↦ by
        simp only [TransitiveBifreeBiset.mk, Quotient.lift_mk] at h
        have hrel : MulOpposite.op (b₁ * b₂⁻¹) • u₀ = (a₁⁻¹ * a₂) • u₀ := by
          rw [MulOpposite.op_mul, mul_smul, mul_smul, eq_inv_smul_iff,
            smul_comm a₁ (MulOpposite.op b₂⁻¹), h, ← smul_comm a₂ (MulOpposite.op b₂⁻¹),
            ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]
        let u_sub : boucSubgroup T S u₀ := ⟨b₁ * b₂⁻¹, ⟨a₁⁻¹ * a₂, hrel⟩⟩
        have hφ := (boucHom_eq_iff S hB.1 u₀ u_sub (a₁⁻¹ * a₂)).mpr hrel
        exact (TransitiveBifreeBiset.mk_eq_mk_iff _ _ _ _ _ _).mpr
          ⟨u_sub, by rw [hφ]; group, by dsimp only [u_sub]; group⟩,
     fun u ↦ by
      obtain ⟨t, s, hts⟩ := ((isTransitiveBiset_iff T S U).mp hTr).2 u₀ u
      exact ⟨TransitiveBifreeBiset.mk (boucSubgroup T S u₀) (boucHom S hB.1 u₀) t s, hts⟩⟩

/-- Quotient-lifting formula for `MulAction.boucEquiv`. -/
lemma boucEquiv_def (hB : IsBifreeBiset T S U) (hTr : IsTransitiveBiset T S U) (u₀ : U)
    (q : TransitiveBifreeBiset (boucSubgroup T S u₀) (boucHom S hB.1 u₀)) :
    boucEquiv hB hTr u₀ q =
      Quotient.liftOn' q (fun p : T × S ↦ p.1 • (MulOpposite.op p.2 • u₀))
        (fun _ _ hxy ↦ (boucEquiv hB hTr u₀).congr_arg (Quotient.sound' hxy)) := by
  induction q using TransitiveBifreeBiset.ind with | mk t s => rfl

/-- Evaluating `MulAction.boucEquiv` at $[t, s]$ gives $t \cdot u_0 \cdot s$. -/
@[simp, grind =] lemma boucEquiv_mk (hB : IsBifreeBiset T S U) (hTr : IsTransitiveBiset T S U)
    (u₀ : U) (t : T) (s : S) :
    boucEquiv hB hTr u₀ (TransitiveBifreeBiset.mk (boucSubgroup T S u₀) (boucHom S hB.1 u₀) t s) =
      t • (MulOpposite.op s • u₀) := rfl

/-- Applying `(MulAction.boucEquiv hB hTr u₀).symm` to $t \cdot u_0 \cdot s$ returns $[t, s]$. -/
@[simp, grind =] lemma boucEquiv_symm_smul (hB : IsBifreeBiset T S U)
    (hTr : IsTransitiveBiset T S U) (u₀ : U) (t : T) (s : S) :
    (boucEquiv hB hTr u₀).symm (t • (MulOpposite.op s • u₀)) =
      TransitiveBifreeBiset.mk (boucSubgroup T S u₀) (boucHom S hB.1 u₀) t s :=
  (boucEquiv hB hTr u₀).symm_apply_eq.mpr (boucEquiv_mk hB hTr u₀ t s).symm

/-- Applying `(MulAction.boucEquiv hB hTr u₀).symm` to the basepoint $u_0$ returns $[1, 1]$. -/
@[simp, grind =] lemma boucEquiv_symm_basepoint (hB : IsBifreeBiset T S U)
    (hTr : IsTransitiveBiset T S U) (u₀ : U) :
    (boucEquiv hB hTr u₀).symm u₀ =
      TransitiveBifreeBiset.mk (boucSubgroup T S u₀) (boucHom S hB.1 u₀) 1 1 :=
  (boucEquiv hB hTr u₀).symm_apply_eq.mpr (by simp)

/-- The bijection `boucEquiv` is an isomorphism of $(T, S)$-bisets. -/
theorem isBisetEquiv_boucEquiv (hB : IsBifreeBiset T S U) (hTr : IsTransitiveBiset T S U)
    (u₀ : U) : IsBisetEquiv T S (boucEquiv hB hTr u₀) :=
  ⟨fun t₀ ↦ TransitiveBifreeBiset.ind fun a b ↦ by
    rw [TransitiveBifreeBiset.left_smul_mk, boucEquiv_mk, boucEquiv_mk, mul_smul],
   fun s₀ ↦ TransitiveBifreeBiset.ind fun a b ↦ by
    rw [TransitiveBifreeBiset.right_smul_mk, boucEquiv_mk, boucEquiv_mk, MulOpposite.unop_op,
      MulOpposite.op_mul, mul_smul, smul_comm]⟩

/-- Bouc's classification of transitive bifree $(T, S)$-bisets: every transitive bifree
$(T, S)$-biset $U$ with basepoint $u_0 \in U$ is isomorphic as a $(T, S)$-biset to
$T \times_{(P, \varphi)} S$ for a subgroup $P \le S$ and an injective homomorphism
$\varphi : P \to^* T$. -/
theorem bouc_classification (hB : IsBifreeBiset T S U) (hTr : IsTransitiveBiset T S U) (u₀ : U) :
    ∃ (P : Subgroup S) (φ : P →* T),
      Function.Injective φ ∧ Nonempty {e : TransitiveBifreeBiset P φ ≃ U // IsBisetEquiv T S e} :=
  ⟨boucSubgroup T S u₀, boucHom S hB.1 u₀, injective_boucHom S hB.1 hB.2 u₀,
    ⟨⟨boucEquiv hB hTr u₀, isBisetEquiv_boucEquiv hB hTr u₀⟩⟩⟩

/-- Given $(a, b) \in T \times S$ conjugating $\Delta(P, \varphi)$ onto $\Delta(Q, \psi)$, the map
$[t, s] \mapsto [t a, b s]$ is a $(T, S)$-biset equivalence. -/
def transitiveBifreeConjEquiv {P Q : Subgroup S} {φ : P →* T} {ψ : Q →* T} (a : T) (b : S)
    (hconj : ∀ p : T × S, p ∈ twistedDiagonalSubgroup P φ ↔
      (a⁻¹ * p.1 * a, b * p.2 * b⁻¹) ∈ twistedDiagonalSubgroup Q ψ) :
    TransitiveBifreeBiset P φ ≃ TransitiveBifreeBiset Q ψ where
  toFun := Quotient.lift (fun x : T × S ↦ TransitiveBifreeBiset.mk Q ψ (x.1 * a) (b * x.2))
    fun x y hxy ↦ by
      have hQ := (hconj (x.1⁻¹ * y.1, x.2 * y.2⁻¹)).mp
        ((mk_eq_mk_iff_mem_twistedDiagonalSubgroup P φ x.1 y.1 x.2 y.2).mp (Quotient.sound hxy))
      rw [mk_eq_mk_iff_mem_twistedDiagonalSubgroup]
      rwa [show (x.1 * a)⁻¹ * (y.1 * a) = a⁻¹ * (x.1⁻¹ * y.1) * a by group,
        show (b * x.2) * (b * y.2)⁻¹ = b * (x.2 * y.2⁻¹) * b⁻¹ by group]
  invFun := Quotient.lift (fun x : T × S ↦ TransitiveBifreeBiset.mk P φ (x.1 * a⁻¹) (b⁻¹ * x.2))
    fun x y hxy ↦ by
      have hmem := (mk_eq_mk_iff_mem_twistedDiagonalSubgroup Q ψ x.1 y.1 x.2 y.2).mp
        (Quotient.sound hxy)
      rw [mk_eq_mk_iff_mem_twistedDiagonalSubgroup, hconj]
      rwa [show a⁻¹ * ((x.1 * a⁻¹)⁻¹ * (y.1 * a⁻¹)) * a = x.1⁻¹ * y.1 by group,
        show b * ((b⁻¹ * x.2) * (b⁻¹ * y.2)⁻¹) * b⁻¹ = x.2 * y.2⁻¹ by group]
  left_inv := TransitiveBifreeBiset.ind fun _ _ ↦
    congr_arg₂ (TransitiveBifreeBiset.mk P φ) (by group) (by group)
  right_inv := TransitiveBifreeBiset.ind fun _ _ ↦
    congr_arg₂ (TransitiveBifreeBiset.mk Q ψ) (by group) (by group)

/-- Quotient-lifting formula for `MulAction.transitiveBifreeConjEquiv`. -/
lemma transitiveBifreeConjEquiv_def {P Q : Subgroup S} {φ : P →* T} {ψ : Q →* T} (a : T) (b : S)
    (hconj : ∀ p : T × S, p ∈ twistedDiagonalSubgroup P φ ↔
      (a⁻¹ * p.1 * a, b * p.2 * b⁻¹) ∈ twistedDiagonalSubgroup Q ψ)
    (q : TransitiveBifreeBiset P φ) :
    transitiveBifreeConjEquiv a b hconj q =
      Quotient.liftOn' q (fun x : T × S ↦ TransitiveBifreeBiset.mk Q ψ (x.1 * a) (b * x.2))
        (fun _ _ hxy ↦ (transitiveBifreeConjEquiv a b hconj).congr_arg (Quotient.sound' hxy)) := by
  induction q using TransitiveBifreeBiset.ind with | mk t s => rfl

/-- Evaluating `MulAction.transitiveBifreeConjEquiv` on $[t, s]$ returns $[t a, b s]$. -/
@[simp, grind =] lemma transitiveBifreeConjEquiv_mk {P Q : Subgroup S} {φ : P →* T} {ψ : Q →* T}
    (a : T) (b : S) (hconj : ∀ p : T × S, p ∈ twistedDiagonalSubgroup P φ ↔
      (a⁻¹ * p.1 * a, b * p.2 * b⁻¹) ∈ twistedDiagonalSubgroup Q ψ) (t : T) (s : S) :
    transitiveBifreeConjEquiv a b hconj (TransitiveBifreeBiset.mk P φ t s) =
      TransitiveBifreeBiset.mk Q ψ (t * a) (b * s) := rfl

/-- Evaluating `(MulAction.transitiveBifreeConjEquiv).symm` on $[t, s]$ returns $[t a^{-1},
b^{-1} s]$. -/
@[simp, grind =] lemma transitiveBifreeConjEquiv_symm_mk {P Q : Subgroup S} {φ : P →* T}
    {ψ : Q →* T} (a : T) (b : S) (hconj : ∀ p : T × S, p ∈ twistedDiagonalSubgroup P φ ↔
      (a⁻¹ * p.1 * a, b * p.2 * b⁻¹) ∈ twistedDiagonalSubgroup Q ψ) (t : T) (s : S) :
    (transitiveBifreeConjEquiv a b hconj).symm (TransitiveBifreeBiset.mk Q ψ t s) =
      TransitiveBifreeBiset.mk P φ (t * a⁻¹) (b⁻¹ * s) := rfl

/-- The bijection `transitiveBifreeConjEquiv` is an isomorphism of $(T, S)$-bisets. -/
theorem isBisetEquiv_transitiveBifreeConjEquiv {P Q : Subgroup S} {φ : P →* T} {ψ : Q →* T}
    (a : T) (b : S) (hconj : ∀ p : T × S, p ∈ twistedDiagonalSubgroup P φ ↔
      (a⁻¹ * p.1 * a, b * p.2 * b⁻¹) ∈ twistedDiagonalSubgroup Q ψ) :
    IsBisetEquiv T S (transitiveBifreeConjEquiv a b hconj) :=
  ⟨fun t₀ ↦ TransitiveBifreeBiset.ind fun x₁ x₂ ↦ by
    rw [TransitiveBifreeBiset.left_smul_mk, transitiveBifreeConjEquiv_mk,
      transitiveBifreeConjEquiv_mk, TransitiveBifreeBiset.left_smul_mk, mul_assoc],
   fun s₀ ↦ TransitiveBifreeBiset.ind fun x₁ x₂ ↦ by
    rw [TransitiveBifreeBiset.right_smul_mk, transitiveBifreeConjEquiv_mk,
      transitiveBifreeConjEquiv_mk, TransitiveBifreeBiset.right_smul_mk, mul_assoc]⟩

/-- Two standard transitive $(T, S)$-bisets $T \times_{(P, \varphi)} S$ and
$T \times_{(Q, \psi)} S$ are isomorphic as $(T, S)$-bisets if and only if there exist $a \in T$ and
$b \in S$ conjugating $\Delta(P, \varphi)$ onto $\Delta(Q, \psi)$. -/
theorem exists_isBisetEquiv_transitiveBifreeBiset_iff (P Q : Subgroup S)
    (φ : P →* T) (ψ : Q →* T) :
    Nonempty {e : TransitiveBifreeBiset P φ ≃ TransitiveBifreeBiset Q ψ // IsBisetEquiv T S e} ↔
      ∃ (a : T) (b : S), ∀ p : T × S, p ∈ twistedDiagonalSubgroup P φ ↔
        (a⁻¹ * p.1 * a, b * p.2 * b⁻¹) ∈ twistedDiagonalSubgroup Q ψ := by
  constructor
  · rintro ⟨⟨e, he⟩⟩
    obtain ⟨⟨a, b⟩, hab⟩ := Quotient.exists_rep (e (TransitiveBifreeBiset.mk P φ 1 1))
    have he11 : e (TransitiveBifreeBiset.mk P φ 1 1) = TransitiveBifreeBiset.mk Q ψ a b := hab.symm
    refine ⟨a, b, fun ⟨t, s⟩ ↦ ?_⟩
    rw [← bisetPointStabilizer_mk_one_one, ← mem_bisetPointStabilizer_mk_iff,
      mem_bisetPointStabilizer_iff, mem_bisetPointStabilizer_iff, ← he11,
      bisetProdSMul_apply, bisetProdSMul_apply, ← he.2 s⁻¹, ← he.1 t, e.injective.eq_iff]
  · exact fun ⟨a, b, hconj⟩ ↦
      ⟨⟨transitiveBifreeConjEquiv a b hconj, isBisetEquiv_transitiveBifreeConjEquiv a b hconj⟩⟩

/-- Two standard transitive $(T, S)$-bisets $T \times_{(P, \varphi)} S$ and
$T \times_{(Q, \psi)} S$ are isomorphic as $(T, S)$-bisets if and only if their twisted diagonal
subgroups $\Delta(P, \varphi)$ and $\Delta(Q, \psi)$ are conjugate in $T \times S$. -/
theorem exists_isBisetEquiv_transitiveBifreeBiset_iff_exists_map_conj (P Q : Subgroup S)
    (φ : P →* T) (ψ : Q →* T) :
    Nonempty {e : TransitiveBifreeBiset P φ ≃ TransitiveBifreeBiset Q ψ // IsBisetEquiv T S e} ↔
      ∃ g : T × S,
        (twistedDiagonalSubgroup P φ).map (MulAut.conj g).toMonoidHom =
          twistedDiagonalSubgroup Q ψ := by
  rw [exists_isBisetEquiv_transitiveBifreeBiset_iff]
  refine ⟨fun ⟨a, b, hconj⟩ ↦ ⟨(a⁻¹, b), ?_⟩, fun ⟨⟨g₁, g₂⟩, hmap⟩ ↦ ⟨g₁⁻¹, g₂, fun ⟨p₁, p₂⟩ ↦ ?_⟩⟩
  · ext ⟨q₁, q₂⟩; rw [Subgroup.mem_map_equiv]
    simpa [MulAut.conj_symm_apply, mul_assoc] using hconj ((MulAut.conj (a⁻¹, b)).symm (q₁, q₂))
  · rw [← hmap, Subgroup.mem_map_equiv]; simp [MulAut.conj_symm_apply, mul_assoc]

-- Non-vacuity and non-tautology witnesses on concrete nontrivial finite symmetric groups
example : Nontrivial (Equiv.Perm (Fin 3)) := inferInstance

example : IsLeftFreeBiset (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) :=
  isLeftFreeBiset_self (Equiv.Perm (Fin 3))

example : ¬ IsLeftFreeBiset (Equiv.Perm (Fin 3)) (Fin 3) :=
  fun hL ↦ by have h1 := hL (Equiv.swap 1 2) 0 (by decide); revert h1; decide

example : IsRightFreeBiset (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) :=
  isRightFreeBiset_self (Equiv.Perm (Fin 3))

example : ¬ IsRightFreeBiset (Equiv.Perm (Fin 3)) (OppositeBiset (Fin 3)) := by
  rw [isRightFreeBiset_oppositeBiset_iff]
  exact fun hL ↦ by have h1 := hL (Equiv.swap 1 2) 0 (by decide); revert h1; decide

example : IsBifreeBiset (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) :=
  isBifreeBiset_self (Equiv.Perm (Fin 3))

example : ¬ IsBifreeBiset (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))
    (TransitiveBifreeBiset (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))
      (1 : Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) →* Equiv.Perm (Fin 3))) := by
  rw [isBifreeBiset_transitiveBifreeBiset_iff]; intro hinj
  have h2 : Equiv.swap (0 : Fin 3) 1 = 1 :=
    congr_arg Subtype.val (hinj (a₁ := ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩) (a₂ := 1) rfl)
  revert h2; decide

example : IsTransitiveBiset (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) :=
  isTransitiveBiset_self (Equiv.Perm (Fin 3))

example : ¬ IsTransitiveBiset (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))
    (AmalgamatedBiset (Equiv.Perm (Fin 3))
      (TransitiveBifreeBiset (⊥ : Subgroup (Equiv.Perm (Fin 3)))
        (1 : (⊥ : Subgroup (Equiv.Perm (Fin 3))) →* Equiv.Perm (Fin 3)))
      (TransitiveBifreeBiset (⊥ : Subgroup (Equiv.Perm (Fin 3)))
        (1 : (⊥ : Subgroup (Equiv.Perm (Fin 3))) →* Equiv.Perm (Fin 3)))) := by
  rintro ⟨_, htr⟩
  let G := Equiv.Perm (Fin 3); let P : Subgroup G := ⊥; let φ : P →* G := 1
  obtain ⟨t, r, htr12⟩ := htr
    (AmalgamatedBiset.mk G (TransitiveBifreeBiset.mk P φ 1 1) (TransitiveBifreeBiset.mk P φ 1 1))
    (AmalgamatedBiset.mk G (TransitiveBifreeBiset.mk P φ 1 (Equiv.swap 0 1))
      (TransitiveBifreeBiset.mk P φ 1 1))
  rw [AmalgamatedBiset.right_smul_mk, TransitiveBifreeBiset.right_smul_mk, MulOpposite.unop_op,
    one_mul, AmalgamatedBiset.left_smul_mk, TransitiveBifreeBiset.left_smul_mk, mul_one,
    AmalgamatedBiset.mk_eq_mk_iff] at htr12
  rcases htr12 with ⟨s, hs1, hs2⟩
  rw [TransitiveBifreeBiset.right_smul_mk, MulOpposite.unop_op, one_mul,
    TransitiveBifreeBiset.mk_eq_mk_iff] at hs1
  rw [TransitiveBifreeBiset.left_smul_mk, mul_one, TransitiveBifreeBiset.mk_eq_mk_iff] at hs2
  rcases hs1 with ⟨⟨u, hu⟩, _, hsu⟩; rcases hs2 with ⟨⟨v, hv⟩, hvs, _⟩
  dsimp only at hsu; rw [Subgroup.mem_bot.mp hu, inv_one, one_mul] at hsu
  rw [show φ ⟨v, hv⟩ = 1 from rfl, mul_one] at hvs; rw [inv_eq_one.mp hvs] at hsu
  revert hsu; decide

example : IsBisetEquiv (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))
    (Equiv.refl (Equiv.Perm (Fin 3))) :=
  IsBisetEquiv.refl (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))

example : ¬ IsBisetEquiv (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))
    (Equiv.swap (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 1)) :=
  fun ⟨hL, _⟩ ↦ by have h1 := hL (Equiv.swap 0 2) 1; revert h1; decide

example : AmalgamatedBisetRel (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))
    (1, Equiv.swap 0 1) (Equiv.swap 0 1, 1) := ⟨Equiv.swap 0 1, by decide, by decide⟩

example : ¬ AmalgamatedBisetRel (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))
    (1, 1) (Equiv.swap 0 1, 1) :=
  fun ⟨s, hs1, hs2⟩ ↦ by rw [show s = 1 by simpa using hs2.symm] at hs1; revert hs1; decide

example : TransitiveBifreeRel (⊤ : Subgroup (Equiv.Perm (Fin 3)))
    (Subgroup.subtype ⊤) (1, Equiv.swap 0 1) (Equiv.swap 0 1, 1) :=
  ⟨⟨Equiv.swap 0 1, trivial⟩, by decide, by decide⟩

example : ¬ TransitiveBifreeRel (⊥ : Subgroup (Equiv.Perm (Fin 3)))
    (1 : (⊥ : Subgroup (Equiv.Perm (Fin 3))) →* Equiv.Perm (Fin 3))
    (1, 1) (Equiv.swap 0 1, 1) := fun ⟨⟨u, hu⟩, hu1, _⟩ ↦ by
  rw [show (1 : (⊥ : Subgroup (Equiv.Perm (Fin 3))) →* Equiv.Perm (Fin 3)) ⟨u, hu⟩ = 1 from rfl,
    mul_one] at hu1
  revert hu1; decide

end TwistedDiagonalAndBoucClassification

end MulAction

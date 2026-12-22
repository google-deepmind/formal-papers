module

public import PaperLib.LinearAlgebra.LinearSet.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Affine Direction Line Property and the Prime Four-Space Conjecture

This module develops invariance properties of `Projectivization.affineDirectionSet`, formulates the
direction-line property `Projectivization.HasDirectionLineProperty` for point sets of size $|F|^2$
in an $F$-vector space $V$, states the open prime four-space direction-line conjecture
`Projectivization.PrimeFourSpaceDirectionLineConjecture`, and proves unconditional base cases and
cardinality sharpness under standard Lean axioms.

## Main declarations

* `Projectivization.affineDirectionSet_image_add_left`,
  `Projectivization.affineDirectionSet_image_semilinearEquiv`,
  `Projectivization.affineDirectionSet_image_linearEquiv`
* `Projectivization.HasDirectionLineProperty`,
  `Projectivization.HasDirectionLineProperty.semilinearEquiv`,
  `Projectivization.hasDirectionLineProperty_semilinearEquiv_iff`
* `Projectivization.PrimeFourSpaceDirectionLineConjecture`,
  `Projectivization.PrimeFourSpaceDirectionLineConjecture.hasDirectionLineProperty`
* `Projectivization.hasDirectionLineProperty_of_finrank_eq_two`,
  `Projectivization.hasDirectionLineProperty_zmod_two_fin_four`,
  `Projectivization.exists_ncard_two_not_line_subset_affineDirectionSet_zmod_two`

## References

* Tim Alderson, *On the Maximality of Additive Codes*, arXiv:2607.22297 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

section Equivariance

variable {F F' V W : Type*} [Field F] [Field F']
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F' W]

/-- Translation invariance of `affineDirectionSet` under `(v₀ + ·)`. -/
theorem affineDirectionSet_image_add_left (v₀ : V) (S : Set V) :
    affineDirectionSet F ((fun x ↦ v₀ + x) '' S) = affineDirectionSet F S := by
  ext P
  simp only [mem_affineDirectionSet_iff, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨u, huS, rfl⟩, _, ⟨v, hvS, rfl⟩, hne, rfl⟩
    have huv : u - v ≠ 0 := by rwa [add_sub_add_left_eq_sub] at hne
    refine ⟨u, huS, v, hvS, huv, ?_⟩
    congr 1
    exact (add_sub_add_left_eq_sub u v v₀).symm
  · rintro ⟨u, huS, v, hvS, huv, rfl⟩
    have hne : (v₀ + u) - (v₀ + v) ≠ 0 := by rwa [add_sub_add_left_eq_sub]
    refine ⟨v₀ + u, ⟨u, huS, rfl⟩, v₀ + v, ⟨v, hvS, rfl⟩, hne, ?_⟩
    congr 1
    exact add_sub_add_left_eq_sub u v v₀

/-- Semilinear equivariance of `affineDirectionSet` under `e : V ≃ₛₗ[σ] W`. -/
theorem affineDirectionSet_image_semilinearEquiv {σ : F →+* F'} {τ : F' →+* F}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) (S : Set V) :
    affineDirectionSet F' (e '' S) = semilinearMapEquiv e '' affineDirectionSet F S := by
  ext Q
  simp only [mem_affineDirectionSet_iff, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨u, huS, rfl⟩, _, ⟨v, hvS, rfl⟩, hne, rfl⟩
    have huv : u - v ≠ 0 := fun h ↦ hne (by rw [← map_sub, h, map_zero])
    refine ⟨mk F (u - v) huv, ⟨u, huS, v, hvS, huv, rfl⟩, ?_⟩
    rw [semilinearMapEquiv_mk]
    congr 1
    exact map_sub e u v
  · rintro ⟨_, ⟨u, huS, v, hvS, huv, rfl⟩, rfl⟩
    have hne : e u - e v ≠ 0 := by
      rw [← map_sub]
      exact fun h ↦ huv (e.injective (h.trans (map_zero e).symm))
    refine ⟨e u, ⟨u, huS, rfl⟩, e v, ⟨v, hvS, rfl⟩, hne, ?_⟩
    rw [semilinearMapEquiv_mk]
    congr 1
    exact (map_sub e u v).symm

/-- Linear equivariance of `affineDirectionSet` under `e : V ≃ₗ[F] W`. -/
theorem affineDirectionSet_image_linearEquiv {W' : Type*} [AddCommGroup W'] [Module F W']
    (e : V ≃ₗ[F] W') (S : Set V) :
    affineDirectionSet F (e '' S) = mapEquiv e '' affineDirectionSet F S :=
  affineDirectionSet_image_semilinearEquiv e S

end Equivariance

section DirectionLineConjecture

/-- A pair `(F, V)` satisfies `HasDirectionLineProperty F V` if $F$ is a finite field and every
subset $T \subseteq V$ of cardinality $|F|^2$ determines all projective points of some projective
line in $\mathbb{P}_F(V)$ (a projective subspace of vector dimension $2$). -/
def HasDirectionLineProperty (F V : Type*) [Field F] [AddCommGroup V] [Module F V] : Prop :=
  Finite F ∧
    ∀ T : Set V, T.ncard = Nat.card F ^ 2 →
      ∃ L : Subspace F V, Module.finrank F L.submodule = 2 ∧
        (L : Set (ℙ F V)) ⊆ affineDirectionSet F T

/-- Definitional unfolding of `Projectivization.HasDirectionLineProperty`. -/
theorem hasDirectionLineProperty_def (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    HasDirectionLineProperty F V =
      (Finite F ∧
        ∀ T : Set V, T.ncard = Nat.card F ^ 2 →
          ∃ L : Subspace F V, Module.finrank F L.submodule = 2 ∧
            (L : Set (ℙ F V)) ⊆ affineDirectionSet F T) := by rfl

/-- Characterization of `Projectivization.HasDirectionLineProperty`. -/
@[simp, grind =]
theorem hasDirectionLineProperty_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V] :
    HasDirectionLineProperty F V ↔
      Finite F ∧
        ∀ T : Set V, T.ncard = Nat.card F ^ 2 →
          ∃ L : Subspace F V, Module.finrank F L.submodule = 2 ∧
            (L : Set (ℙ F V)) ⊆ affineDirectionSet F T := by rfl

private lemma finrank_semilinearEquiv_eq {K L U W : Type*} [DivisionRing K] [DivisionRing L]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module L W]
    {σ : K →+* L} {τ : L →+* K} [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : U ≃ₛₗ[σ] W) :
    Module.finrank K U = Module.finrank L W := by
  have hbij : Function.Bijective σ :=
    ⟨Function.LeftInverse.injective (g := τ)
        fun _ ↦ RingHomInvPair.comp_apply_eq₂ (σ := τ) (σ' := σ),
      Function.RightInverse.surjective (g := τ)
        fun _ ↦ RingHomInvPair.comp_apply_eq₂ (σ := σ) (σ' := τ)⟩
  have hr := lift_rank_eq_of_equiv_equiv σ e.toAddEquiv hbij (fun r m ↦ e.map_smulₛₗ r m)
  simpa [Module.finrank] using congrArg Cardinal.toNat hr

/-- Transport of `HasDirectionLineProperty` along a semilinear isomorphism `e : V ≃ₛₗ[σ] W`. -/
theorem HasDirectionLineProperty.semilinearEquiv {F F' V W : Type*} [Field F] [Field F']
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F' W]
    {σ : F →+* F'} {τ : F' →+* F} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : V ≃ₛₗ[σ] W) (h : HasDirectionLineProperty F V) :
    HasDirectionLineProperty F' W := by
  rw [hasDirectionLineProperty_iff] at h ⊢
  rcases h with ⟨hFinF, h⟩
  let eF : F ≃ F' :=
    { toFun := σ
      invFun := τ
      left_inv := fun _ ↦ RingHomInvPair.comp_apply_eq₂ (σ := τ) (σ' := σ)
      right_inv := fun _ ↦ RingHomInvPair.comp_apply_eq₂ (σ := σ) (σ' := τ) }
  refine ⟨Finite.of_equiv F eF, fun T hT ↦ ?_⟩
  have hcardF : Nat.card F = Nat.card F' := Nat.card_congr eF
  have hpre : (e.symm '' T).ncard = Nat.card F ^ 2 := by
    rw [Set.ncard_image_of_injective T e.symm.injective, hcardF, hT]
  obtain ⟨L, hdim, hsub⟩ := h (e.symm '' T) hpre
  refine ⟨Subspace.map e.toLinearMap e.injective L, ?_, ?_⟩
  · rw [Subspace.submodule_map]
    exact (finrank_semilinearEquiv_eq (e.submoduleMap L.submodule)).symm.trans hdim
  · intro Q hQ
    rw [Subspace.coe_map] at hQ
    obtain ⟨P, hPL, rfl⟩ := hQ
    have hdir := Set.mem_image_of_mem (semilinearMapEquiv e) (hsub hPL)
    rw [← affineDirectionSet_image_semilinearEquiv e (e.symm '' T)] at hdir
    have himg : e '' (e.symm '' T) = T := by
      ext w
      simp only [Set.mem_image]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hw⟩ ↦ by simpa [← hw] using hx,
        fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
    rwa [himg] at hdir

/-- Equivalence of `HasDirectionLineProperty` across a semilinear isomorphism `e : V ≃ₛₗ[σ] W`. -/
theorem hasDirectionLineProperty_semilinearEquiv_iff {F F' V W : Type*} [Field F] [Field F']
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F' W]
    {σ : F →+* F'} {τ : F' →+* F} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : V ≃ₛₗ[σ] W) :
    HasDirectionLineProperty F V ↔ HasDirectionLineProperty F' W :=
  ⟨HasDirectionLineProperty.semilinearEquiv e, HasDirectionLineProperty.semilinearEquiv e.symm⟩

/-- Open conjecture on directions determined by $p^2$-point sets in $\mathrm{AG}(4, p)$: for every
prime $p$, every subset of $(\mathrm{Fin}\;4 \to \mathbb{Z}/p\mathbb{Z})$ of size $p^2$ determines
all points of some projective line in $\mathrm{PG}(3, p)$. -/
def PrimeFourSpaceDirectionLineConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], HasDirectionLineProperty (ZMod p) (Fin 4 → ZMod p)

/-- Definitional unfolding of `Projectivization.PrimeFourSpaceDirectionLineConjecture`. -/
theorem primeFourSpaceDirectionLineConjecture_def :
    PrimeFourSpaceDirectionLineConjecture =
      (∀ (p : ℕ) [Fact p.Prime], HasDirectionLineProperty (ZMod p) (Fin 4 → ZMod p)) := by rfl

/-- Characterization of `Projectivization.PrimeFourSpaceDirectionLineConjecture`. -/
@[simp, grind =]
theorem primeFourSpaceDirectionLineConjecture_iff :
    PrimeFourSpaceDirectionLineConjecture ↔
      ∀ (p : ℕ) [Fact p.Prime], HasDirectionLineProperty (ZMod p) (Fin 4 → ZMod p) := by rfl

/-- Under `PrimeFourSpaceDirectionLineConjecture`, every $4$-dimensional vector space $V$ over a
finite field $F$ of prime cardinality satisfies `HasDirectionLineProperty F V`. -/
theorem PrimeFourSpaceDirectionLineConjecture.hasDirectionLineProperty
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hconj : PrimeFourSpaceDirectionLineConjecture)
    (hp : (Nat.card F).Prime) (hdim : Module.finrank F V = 4) :
    HasDirectionLineProperty F V := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  set p := Fintype.card F
  have hp' : p.Prime := by simpa [p, Nat.card_eq_fintype_card] using hp
  have _ : Fact p.Prime := ⟨hp'⟩
  let φ : ZMod p ≃+* F := ZMod.ringEquivOfPrime F hp' rfl
  have _ : RingHomInvPair φ.toRingHom φ.symm.toRingHom :=
    ⟨RingHom.ext φ.symm_apply_apply, RingHom.ext φ.apply_symm_apply⟩
  have _ : RingHomInvPair φ.symm.toRingHom φ.toRingHom :=
    ⟨RingHom.ext φ.apply_symm_apply, RingHom.ext φ.symm_apply_apply⟩
  let eF : (Fin 4 → ZMod p) ≃ₛₗ[φ.toRingHom] (Fin 4 → F) :=
    { toFun := fun x i ↦ φ (x i)
      map_add' := fun x y ↦ by ext i; simp [map_add]
      map_smul' := fun c x ↦ by ext i; simp [map_mul]
      invFun := fun y i ↦ φ.symm (y i)
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext i; simp }
  have h1 : HasDirectionLineProperty F (Fin 4 → F) :=
    (hconj p).semilinearEquiv eF
  let bV : Module.Basis (Fin 4) F V :=
    (Module.finBasis F V).reindex (finCongr hdim)
  exact h1.semilinearEquiv bV.equivFun.symm

/-- Unconditional two-dimensional case: if $\dim_F V = 2$ over a finite field $F$, then
`HasDirectionLineProperty F V` holds because any subset of size $|F|^2 = |V|$ equals $V$ and
determines all directions in the projective line $\mathbb{P}_F(V)$. -/
theorem hasDirectionLineProperty_of_finrank_eq_two {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hV : Module.finrank F V = 2) :
    HasDirectionLineProperty F V := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have _ : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  rw [hasDirectionLineProperty_iff]
  refine ⟨inferInstance, fun T hT ↦ ?_⟩
  have hcardV : (Set.univ : Set V).ncard = Nat.card F ^ 2 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := V),
      hV, Nat.card_eq_fintype_card]
  have hTeq : T = (⊤ : Submodule F V) := by
    change T = Set.univ
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ T) (by rw [hcardV, hT])
  refine ⟨⊤, by rw [Subspace.submodule.map_top, finrank_top, hV], ?_⟩
  rw [hTeq, affineDirectionSet_eq_linearSet, linearSet_top]
  exact Set.subset_univ _

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Unconditional prime base case $p = 2$: every $4$-element subset of
`Fin 4 → ZMod 2` determines all three points of a projective line in $\mathrm{PG}(3, 2)$. -/
theorem hasDirectionLineProperty_zmod_two_fin_four :
    HasDirectionLineProperty (ZMod 2) (Fin 4 → ZMod 2) := by
  rw [hasDirectionLineProperty_iff]
  refine ⟨inferInstance, fun T hT ↦ ?_⟩
  rw [Nat.card_zmod] at hT
  obtain ⟨a, b, haT, hbT, hab, hsub2⟩ : ∃ a b, a ∈ T ∧ b ∈ T ∧ a ≠ b ∧ {a, b} ⊆ T := by
    have hnt : T.Nontrivial := (Set.one_lt_ncard_iff_nontrivial).mp (by omega)
    obtain ⟨a, ha, b, hb, hab⟩ := hnt
    exact ⟨a, b, ha, hb, hab, Set.pair_subset ha hb⟩
  have hdiff_ne : (T \ {a, b}).Nonempty := by
    rw [← Set.ncard_pos, Set.ncard_sdiff hsub2, Set.ncard_pair hab]
    omega
  obtain ⟨c, hcT, hcab⟩ := hdiff_ne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcab
  rcases hcab with ⟨hca, hcb⟩
  let u := b - a
  let v := c - a
  have hu0 : u ≠ 0 := sub_ne_zero.mpr hab.symm
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hca
  have huv : u ≠ v := fun h ↦ hcb (sub_left_inj.mp h.symm)
  let W : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {u, v}
  have hli : LinearIndependent (ZMod 2) ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • u + g 1 • v = 0 := by simpa [Fin.sum_univ_two] using hg
    rcases zmod_two_eq_zero_or_one (g 0) with hg0 | hg0 <;>
      rcases zmod_two_eq_zero_or_one (g 1) with hg1 | hg1
    · fin_cases i <;> simp [hg0, hg1]
    · simp only [hg0, zero_smul, hg1, one_smul, zero_add] at hsum
      exact absurd hsum hv0
    · simp only [hg0, one_smul, hg1, zero_smul, add_zero] at hsum
      exact absurd hsum hu0
    · simp only [hg0, hg1, one_smul] at hsum
      have heq : u = v := by
        have h2 : u = -v := eq_neg_of_add_eq_zero_left hsum
        rwa [show -v = v by ext j; exact CharTwo.neg_eq _] at h2
      exact absurd heq huv
  have hdimW : Module.finrank (ZMod 2) W = 2 := by
    have hrange : Set.range ![u, v] = {u, v} := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [show W = Submodule.span (ZMod 2) (Set.range ![u, v]) by rw [hrange],
      finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨W.projectivization, by rwa [Subspace.submodule.apply_symm_apply], ?_⟩
  intro P hP
  induction P using ind with | h w hw =>
  have hwW : w ∈ W := (Submodule.mk_mem_projectivization_iff W hw).mp hP
  rw [Submodule.mem_span_pair] at hwW
  obtain ⟨r, s, rfl⟩ := hwW
  rcases zmod_two_eq_zero_or_one r with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one s with rfl | rfl
  · simp at hw
  · exact ⟨c, hcT, a, haT, hv0, by congr 1; simp [v]⟩
  · exact ⟨b, hbT, a, haT, hu0, by congr 1; simp [u]⟩
  · have hcb_ne : c - b ≠ 0 := sub_ne_zero.mpr hcb
    refine ⟨c, hcT, b, hbT, hcb_ne, ?_⟩
    congr 1
    ext j
    simp only [one_smul, Pi.add_apply, Pi.sub_apply, u, v]
    exact ((by decide : ∀ x y z : ZMod 2, (y - x) + (z - x) = z - y) (a j) (b j) (c j)).symm

/-- Cardinality sharpness on `Fin 4 → ZMod 2`: a $2$-element subset determines only a single
projective point and therefore cannot contain any projective line of $\mathrm{PG}(3, 2)$. -/
theorem exists_ncard_two_not_line_subset_affineDirectionSet_zmod_two :
    ∃ T : Set (Fin 4 → ZMod 2), T.ncard = 2 ∧
      ∀ L : Subspace (ZMod 2) (Fin 4 → ZMod 2),
        Module.finrank (ZMod 2) L.submodule = 2 →
          ¬ (L : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) ⊆ affineDirectionSet (ZMod 2) T := by
  let e₀ : Fin 4 → ZMod 2 := Pi.single 0 (1 : ZMod 2)
  have he₀ : e₀ ≠ 0 := fun h ↦ one_ne_zero (α := ZMod 2) (by simpa [e₀] using congrFun h 0)
  refine ⟨{0, e₀}, Set.ncard_pair he₀.symm, fun L hdim hsub ↦ ?_⟩
  have hdir_sub : affineDirectionSet (ZMod 2) ({0, e₀} : Set (Fin 4 → ZMod 2)) ⊆
      {mk (ZMod 2) e₀ he₀} := by
    rintro P ⟨u, hu, v, hv, huv, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd (sub_self _) huv
    · rw [Set.mem_singleton_iff, mk_eq_mk_iff]
      refine ⟨1, ?_⟩
      ext j; simp [CharTwo.neg_eq]
    · rw [Set.mem_singleton_iff, mk_eq_mk_iff]
      exact ⟨1, by simp⟩
    · exact absurd (sub_self _) huv
  have hL_le : (L : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))).ncard ≤ 1 :=
    (Set.ncard_le_ncard (hsub.trans hdir_sub)).trans (by simp)
  let bL : Module.Basis (Fin 2) (ZMod 2) L.submodule :=
    (Module.finBasis (ZMod 2) L.submodule).reindex (finCongr hdim)
  have hw₀ : (bL 0 : Fin 4 → ZMod 2) ≠ 0 := fun h ↦ bL.ne_zero 0 (Subtype.ext h)
  have hw₁ : (bL 1 : Fin 4 → ZMod 2) ≠ 0 := fun h ↦ bL.ne_zero 1 (Subtype.ext h)
  let P₁ := mk (ZMod 2) (bL 0 : Fin 4 → ZMod 2) hw₀
  let P₂ := mk (ZMod 2) (bL 1 : Fin 4 → ZMod 2) hw₁
  have hP₁ : P₁ ∈ (L : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) :=
    (Subspace.mem_submodule_iff L hw₀).mp (bL 0).property
  have hP₂ : P₂ ∈ (L : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) :=
    (Subspace.mem_submodule_iff L hw₁).mp (bL 1).property
  have hP12 : P₁ ≠ P₂ := fun heq ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff _ _ _ hw₀ hw₁).mp heq
    have hc1 : (c : ZMod 2) = 1 :=
      (zmod_two_eq_zero_or_one c.val).resolve_left fun h0 ↦ c.ne_zero h0
    rw [Units.smul_def, hc1, one_smul] at hc
    exact absurd (bL.injective (Subtype.ext hc)) (by decide : (1 : Fin 2) ≠ 0)
  have _ : Finite (ℙ (ZMod 2) (Fin 4 → ZMod 2)) := by
    have _ : Finite {v : Fin 4 → ZMod 2 // v ≠ 0} := Subtype.finite
    exact Quotient.finite _
  have h2le : 2 ≤ (L : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))).ncard :=
    (Set.ncard_pair hP12).symm.trans_le
      (Set.ncard_le_ncard (Set.pair_subset hP₁ hP₂) (Set.toFinite _))
  omega

end DirectionLineConjecture

end Projectivization

module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneRentschler
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.GTree.FixedPoint

/-!
# Bass–Serre Tree of `Aut_L(L[X_0, X_1]) ⋊ Gal(L/K)`

This module constructs the Bass–Serre tree associated to Jung's amalgamated free product
decomposition `Aut_L(L[X_0, X_1]) = A *_{A ∩ J} J` and extends the left-translation action to a
without-inversions action of the semidirect product `Aut_L(L[X_0, X_1]) ⋊ Gal(L/K)`.

## Main declarations

- `MvPolynomial.PlaneFormDescent.isElliptic_of_pow_eq_one`: every torsion element acting on a
  `TauCeti.GTree` without inversions fixes a vertex.
- `MvPolynomial.PlaneFormDescent.bassSerreGraph`, `bassSerreGraph_isTree`: the bipartite coset
  graph on `(G₀ ⧸ A) ⊕ (G₀ ⧸ J)` with darts `(G₀ ⧸ (A ⊓ J)) ⊕ (G₀ ⧸ (A ⊓ J))` is a Serre tree
  (connectedness from `affineSubgroup_sup_jonquieresSubgroup_eq_top`, acyclicity from
  `AltWord.eval_not_mem_affine` and `AltWord.eval_not_mem_jonquieres`).
- `MvPolynomial.PlaneFormDescent.galAutAction`, `bassSerreTree`: coefficientwise conjugation of
  `Gal(L/K)` on `Aut_L(L[X_0, X_1])` preserves `A` and `J`, inducing a `TauCeti.GTree` action of
  `Aut_L(L[X_0, X_1]) ⋊ Gal(L/K)`.

## References

- J.-P. Serre, *Trees*, Chapter I, §4 and §6.5.
- T. Kambayashi, *On the absence of nontrivial separable forms of the affine plane*,
  J. Algebra **35** (1975), 449–456.
-/

@[expose] public section

open MvPolynomial MvPolynomial.PlaneAutomorphism TauCeti
open scoped Polynomial

namespace MvPolynomial.PlaneFormDescent

/-! ### 1. Finite-order elements of a `G`-tree are elliptic -/

section TorsionElliptic

private lemma exists_first_dart {Γ : SerreGraph} {a b : Γ.V} (q : Γ.Path a b)
    (hq : 0 < q.length) :
    ∃ (c : Γ.V) (f : Quiver.Hom a c) (r : Γ.Path c b),
      q = f.toPath.comp r ∧ (SerreGraph.Path.darts Γ q).head? = some f.val ∧
        q.length = r.length + 1 := by
  induction q with
  | nil => simp at hq
  | @cons d b q' e ih =>
    cases q' with
    | nil =>
      refine ⟨b, e, Quiver.Path.nil, ?_, ?_, ?_⟩
      · simp [Quiver.Hom.toPath]
      · simp
      · simp
    | @cons d' d q'' k =>
      obtain ⟨c, f, r, hq', hhead, hlen⟩ := ih (by simp)
      refine ⟨c, f, r.cons e, ?_, ?_, ?_⟩
      · rw [hq', Quiver.Path.comp_cons]
      · rw [SerreGraph.Path.darts_cons, List.head?_append_of_ne_nil]
        · exact hhead
        · intro hnil
          rw [hnil] at hhead
          simp at hhead
      · simp only [Quiver.Path.length_cons, hlen]

/-- Every element of finite order acting on a `TauCeti.GTree` without inversions fixes a vertex. -/
theorem isElliptic_of_pow_eq_one {G : Type*} [Group G] (T : GTree G) {g : G} {n : ℕ}
    (hn : 0 < n) (hgn : g ^ n = 1) : T.IsElliptic g := by
  by_contra hnot
  have hpos : 0 < T.translationLength g :=
    Nat.pos_of_ne_zero (mt T.translationLength_eq_zero_iff.mp hnot)
  obtain ⟨x, hx⟩ := T.exists_dist_eq_translationLength g
  obtain ⟨p, hp, -⟩ := T.isTree.existsUnique_isReduced x (g • x)
  have hplen : p.length = T.translationLength g := by
    rw [← T.isTree.isAcyclic.dist_eq_length hp, hx]
  have hnoback : ∀ e ∈ (SerreGraph.Path.darts T.toSerreGraph p).getLast?,
      ∀ f ∈ (SerreGraph.Path.darts T.toSerreGraph p).head?, g • f ≠ T.rev e := by
    have haux : ∀ {v : T.V} (hv : g • x = v) (p : T.Path x v),
        SerreGraph.Path.IsReduced T.toSerreGraph p → p.length = T.translationLength g →
        ∀ e ∈ (SerreGraph.Path.darts T.toSerreGraph p).getLast?,
        ∀ f ∈ (SerreGraph.Path.darts T.toSerreGraph p).head?, g • f ≠ T.rev e := by
      intro v hv p hp hplen e he f hf hback
      cases p with
      | nil =>
        simp only [Quiver.Path.length_nil] at hplen
        omega
      | @cons b _ q e' =>
        have he_eq : e = e'.val := by
          simp only [SerreGraph.Path.darts_cons,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, Option.mem_some_iff] at he
          exact he.symm
        subst he_eq
        cases q with
        | nil =>
          have hf_eq : f = e'.val := by
            simp only [SerreGraph.Path.darts_cons, SerreGraph.Path.darts_nil, List.nil_append,
              List.head?_cons, Option.mem_some_iff] at hf
            exact hf.symm
          subst hf_eq
          exact T.smul_ne_rev g e'.val hback
        | @cons c b q' k =>
          obtain ⟨y, f', r, hq_eq, hq_head, hq_len⟩ :=
            exists_first_dart (q'.cons k) (by simp)
          have hf_eq : f = f'.val := by
            have hne : SerreGraph.Path.darts T.toSerreGraph (q'.cons k) ≠ [] := by
              intro hnil
              rw [hnil] at hq_head
              simp at hq_head
            rw [SerreGraph.Path.darts_cons, List.head?_append_of_ne_nil _ hne, hq_head] at hf
            exact (Option.some.inj hf).symm
          subst hf_eq
          have hr_red : SerreGraph.Path.IsReduced T.toSerreGraph r := by
            have hq_red : SerreGraph.Path.IsReduced T.toSerreGraph (q'.cons k) := hp.of_cons _
            rw [hq_eq] at hq_red
            exact hq_red.of_comp_right _
          have hgy : g • y = b := by
            have h1 : T.tgt f'.val = y := f'.property.2
            have h2 : T.src e'.val = b := e'.property.1
            calc g • y = g • T.tgt f'.val := by rw [h1]
              _ = T.tgt (g • f'.val) := (T.tgt_smul g f'.val).symm
              _ = T.tgt (T.rev e'.val) := by rw [hback]
              _ = T.src e'.val := T.tgt_rev e'.val
              _ = b := h2
          have hdist_y : T.dist y (g • y) = r.length := by
            rw [hgy]
            exact T.isTree.isAcyclic.dist_eq_length hr_red
          have hle := T.translationLength_le g y
          rw [hdist_y] at hle
          simp only [Quiver.Path.length_cons] at hplen hq_len
          omega
    exact haux rfl p hp hplen
  have hmul := GTree.dist_pow_smul_eq_mul hp hnoback n
  rw [hgn, one_smul, SerreGraph.dist_self, hx] at hmul
  have : 0 < n * T.translationLength g := Nat.mul_pos hn hpos
  omega

end TorsionElliptic

/-! ### 2. Bass–Serre tree of `Aut_L(L[X_0, X_1])` -/

section BassSerreTree

/-- Shorthand for `Aut_L(L[X_0, X_1])`. -/
abbrev PlaneAut (L : Type*) [Field L] :=
  MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L

/-- The intersection subgroup `A ⊓ J` of affine and Jonquières automorphisms. -/
noncomputable def interSubgroup (L : Type*) [Field L] : Subgroup (PlaneAut L) :=
  affineSubgroup (Fin 2) L ⊓ jonquieresSubgroup L

@[simp]
theorem mem_interSubgroup_iff {L : Type*} [Field L] (σ : PlaneAut L) :
    σ ∈ interSubgroup L ↔ σ ∈ affineSubgroup (Fin 2) L ∧ σ ∈ jonquieresSubgroup L :=
  Iff.rfl

/-- Canonical projection `G₀ ⧸ (A ⊓ J) → G₀ ⧸ A`. -/
noncomputable def cosetToAffine (L : Type*) [Field L] :
    PlaneAut L ⧸ interSubgroup L → PlaneAut L ⧸ affineSubgroup (Fin 2) L :=
  Quotient.lift (fun g : PlaneAut L ↦ (g : PlaneAut L ⧸ affineSubgroup (Fin 2) L))
    (fun _ _ h ↦ QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply.mp h).1))

/-- Canonical projection `G₀ ⧸ (A ⊓ J) → G₀ ⧸ J`. -/
noncomputable def cosetToJonquieres (L : Type*) [Field L] :
    PlaneAut L ⧸ interSubgroup L → PlaneAut L ⧸ jonquieresSubgroup L :=
  Quotient.lift (fun g : PlaneAut L ↦ (g : PlaneAut L ⧸ jonquieresSubgroup L))
    (fun _ _ h ↦ QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply.mp h).2))

@[simp]
theorem cosetToAffine_mk {L : Type*} [Field L] (g : PlaneAut L) :
    cosetToAffine L (g : PlaneAut L ⧸ interSubgroup L) =
      (g : PlaneAut L ⧸ affineSubgroup (Fin 2) L) :=
  rfl

@[simp]
theorem cosetToJonquieres_mk {L : Type*} [Field L] (g : PlaneAut L) :
    cosetToJonquieres L (g : PlaneAut L ⧸ interSubgroup L) =
      (g : PlaneAut L ⧸ jonquieresSubgroup L) :=
  rfl

/-- The bipartite Bass–Serre graph associated to the amalgam
`Aut_L(L[X_0, X_1]) = A *_{A ∩ J} J`. -/
noncomputable def bassSerreGraph (L : Type*) [Field L] : SerreGraph where
  V := (PlaneAut L ⧸ affineSubgroup (Fin 2) L) ⊕ (PlaneAut L ⧸ jonquieresSubgroup L)
  E := (PlaneAut L ⧸ interSubgroup L) ⊕ (PlaneAut L ⧸ interSubgroup L)
  src
    | Sum.inl q => Sum.inl (cosetToAffine L q)
    | Sum.inr q => Sum.inr (cosetToJonquieres L q)
  rev
    | Sum.inl q => Sum.inr q
    | Sum.inr q => Sum.inl q
  rev_rev e := by cases e <;> rfl
  rev_ne e := by cases e <;> simp

@[simp]
theorem bassSerreGraph_src_inl {L : Type*} [Field L] (g : PlaneAut L) :
    (bassSerreGraph L).src (Sum.inl (g : PlaneAut L ⧸ interSubgroup L)) =
      Sum.inl (g : PlaneAut L ⧸ affineSubgroup (Fin 2) L) :=
  rfl

@[simp]
theorem bassSerreGraph_src_inr {L : Type*} [Field L] (g : PlaneAut L) :
    (bassSerreGraph L).src (Sum.inr (g : PlaneAut L ⧸ interSubgroup L)) =
      Sum.inr (g : PlaneAut L ⧸ jonquieresSubgroup L) :=
  rfl

@[simp]
theorem bassSerreGraph_tgt_inl {L : Type*} [Field L] (g : PlaneAut L) :
    (bassSerreGraph L).tgt (Sum.inl (g : PlaneAut L ⧸ interSubgroup L)) =
      Sum.inr (g : PlaneAut L ⧸ jonquieresSubgroup L) :=
  rfl

@[simp]
theorem bassSerreGraph_tgt_inr {L : Type*} [Field L] (g : PlaneAut L) :
    (bassSerreGraph L).tgt (Sum.inr (g : PlaneAut L ⧸ interSubgroup L)) =
      Sum.inl (g : PlaneAut L ⧸ affineSubgroup (Fin 2) L) :=
  rfl

@[simp]
theorem bassSerreGraph_rev_inl {L : Type*} [Field L] (q : PlaneAut L ⧸ interSubgroup L) :
    (bassSerreGraph L).rev (Sum.inl q) = Sum.inr q :=
  rfl

@[simp]
theorem bassSerreGraph_rev_inr {L : Type*} [Field L] (q : PlaneAut L ⧸ interSubgroup L) :
    (bassSerreGraph L).rev (Sum.inr q) = Sum.inl q :=
  rfl

/-- Left translation by `PlaneAut L` as an automorphism of `bassSerreGraph L`. -/
private noncomputable def leftMulAut {L : Type*} [Field L] (σ : PlaneAut L) :
    (bassSerreGraph L).Aut where
  equivV := Equiv.sumCongr (MulAction.toPerm σ) (MulAction.toPerm σ)
  equivE := Equiv.sumCongr (MulAction.toPerm σ) (MulAction.toPerm σ)
  map_src e := by
    cases e with
    | inl q => exact Quotient.inductionOn q fun _ ↦ rfl
    | inr q => exact Quotient.inductionOn q fun _ ↦ rfl
  map_rev e := by cases e <;> rfl

private lemma bassSerreGraph_connected (L : Type*) [Field L] [CharZero L] :
    (bassSerreGraph L).Connected := by
  let v₀ : (bassSerreGraph L).V :=
    Sum.inl ((1 : PlaneAut L) : PlaneAut L ⧸ affineSubgroup (Fin 2) L)
  rw [SerreGraph.connected_iff]
  refine ⟨⟨v₀⟩, (bassSerreGraph L).preconnected_iff.mpr fun u v ↦ ?_⟩
  suffices hreach : ∀ w : (bassSerreGraph L).V, Nonempty ((bassSerreGraph L).Path v₀ w) by
    obtain ⟨pu⟩ := hreach u
    obtain ⟨pv⟩ := hreach v
    exact ⟨pu.reverse.comp pv⟩
  let H : Subgroup (PlaneAut L) :=
    { carrier := {g | Nonempty ((bassSerreGraph L).Path v₀
        (Sum.inl (g : PlaneAut L ⧸ affineSubgroup (Fin 2) L)))}
      one_mem' := ⟨Quiver.Path.nil⟩
      mul_mem' := by
        rintro g₁ g₂ ⟨p₁⟩ ⟨p₂⟩
        let q := (leftMulAut g₁).toHom.toPrefunctor.mapPath p₂
        have hsrc : (leftMulAut g₁).toHom.mapV v₀ =
            Sum.inl (g₁ : PlaneAut L ⧸ affineSubgroup (Fin 2) L) := by
          rw [SerreGraph.Iso.toHom_mapV]
          change Sum.inl (QuotientGroup.mk (g₁ * (1 : PlaneAut L)) :
            PlaneAut L ⧸ affineSubgroup (Fin 2) L) = _
          rw [mul_one]
        let v₂ : (bassSerreGraph L).V :=
          Sum.inl (g₂ : PlaneAut L ⧸ affineSubgroup (Fin 2) L)
        have htgt : (leftMulAut g₁).toHom.mapV v₂ =
            Sum.inl ((g₁ * g₂ : PlaneAut L) : PlaneAut L ⧸ affineSubgroup (Fin 2) L) := by
          rw [SerreGraph.Iso.toHom_mapV]
          rfl
        exact ⟨p₁.comp (q.cast hsrc htgt)⟩
      inv_mem' := by
        rintro g ⟨p⟩
        let q := (leftMulAut g⁻¹).toHom.toPrefunctor.mapPath p
        have hsrc : (leftMulAut g⁻¹).toHom.mapV v₀ =
            Sum.inl ((g⁻¹ : PlaneAut L) : PlaneAut L ⧸ affineSubgroup (Fin 2) L) := by
          rw [SerreGraph.Iso.toHom_mapV]
          change Sum.inl (QuotientGroup.mk (g⁻¹ * (1 : PlaneAut L)) :
            PlaneAut L ⧸ affineSubgroup (Fin 2) L) = _
          rw [mul_one]
        let vg : (bassSerreGraph L).V :=
          Sum.inl (g : PlaneAut L ⧸ affineSubgroup (Fin 2) L)
        have htgt : (leftMulAut g⁻¹).toHom.mapV vg = v₀ := by
          rw [SerreGraph.Iso.toHom_mapV]
          change Sum.inl (QuotientGroup.mk (g⁻¹ * g) :
            PlaneAut L ⧸ affineSubgroup (Fin 2) L) = _
          rw [inv_mul_cancel]
        exact ⟨(q.cast hsrc htgt).reverse⟩ }
  have hA : affineSubgroup (Fin 2) L ≤ H := by
    intro a ha
    have hcos : (a : PlaneAut L ⧸ affineSubgroup (Fin 2) L) =
        ((1 : PlaneAut L) : PlaneAut L ⧸ affineSubgroup (Fin 2) L) := by
      rw [QuotientGroup.eq, mul_one]
      exact (affineSubgroup (Fin 2) L).inv_mem ha
    exact ⟨Quiver.Path.nil.cast rfl (congrArg Sum.inl hcos.symm)⟩
  have hJ : jonquieresSubgroup L ≤ H := by
    intro j hj
    have hcos : (j : PlaneAut L ⧸ jonquieresSubgroup L) =
        ((1 : PlaneAut L) : PlaneAut L ⧸ jonquieresSubgroup L) := by
      rw [QuotientGroup.eq, mul_one]
      exact (jonquieresSubgroup L).inv_mem hj
    let v₁ : (bassSerreGraph L).V :=
      Sum.inr ((1 : PlaneAut L) : PlaneAut L ⧸ jonquieresSubgroup L)
    let vj : (bassSerreGraph L).V :=
      Sum.inl (j : PlaneAut L ⧸ affineSubgroup (Fin 2) L)
    let e₁ : Quiver.Hom v₀ v₁ :=
      ⟨Sum.inl ((1 : PlaneAut L) : PlaneAut L ⧸ interSubgroup L), rfl, rfl⟩
    let e₂ : Quiver.Hom v₁ vj :=
      ⟨Sum.inr (j : PlaneAut L ⧸ interSubgroup L),
        by change Sum.inr _ = Sum.inr _; exact congrArg Sum.inr hcos, rfl⟩
    exact ⟨e₁.toPath.cons e₂⟩
  have htop : H = ⊤ := by
    rw [eq_top_iff, ← affineSubgroup_sup_jonquieresSubgroup_eq_top]
    exact sup_le hA hJ
  have hleft : ∀ g : PlaneAut L, Nonempty ((bassSerreGraph L).Path v₀
      (Sum.inl (g : PlaneAut L ⧸ affineSubgroup (Fin 2) L))) := fun g ↦ by
    have hg : g ∈ H := by rw [htop]; trivial
    exact hg
  intro w
  cases w with
  | inl q => exact Quotient.inductionOn q fun g ↦ hleft g
  | inr q =>
    refine Quotient.inductionOn q fun g ↦ ?_
    obtain ⟨p⟩ := hleft g
    let va : (bassSerreGraph L).V :=
      Sum.inl (g : PlaneAut L ⧸ affineSubgroup (Fin 2) L)
    let vb : (bassSerreGraph L).V :=
      Sum.inr (g : PlaneAut L ⧸ jonquieresSubgroup L)
    let e : Quiver.Hom va vb :=
      ⟨Sum.inl (g : PlaneAut L ⧸ interSubgroup L), rfl, rfl⟩
    exact ⟨p.cons e⟩

private def vertexRep {L : Type*} [Field L] (u : (bassSerreGraph L).V) (g : PlaneAut L) : Prop :=
  match u with
  | Sum.inl q => (g : PlaneAut L ⧸ affineSubgroup (Fin 2) L) = q
  | Sum.inr q => (g : PlaneAut L ⧸ jonquieresSubgroup L) = q

private def dartRep {L : Type*} [Field L] (e : (bassSerreGraph L).E) (g : PlaneAut L) : Prop :=
  match e with
  | Sum.inl q => (g : PlaneAut L ⧸ interSubgroup L) = q
  | Sum.inr q => (g : PlaneAut L ⧸ interSubgroup L) = q

private lemma reduced_path_to_altWord {L : Type*} [Field L] {u v : (bassSerreGraph L).V}
    (p : (bassSerreGraph L).Path u v)
    (hp : SerreGraph.Path.IsReduced (bassSerreGraph L) p) (hne : 0 < p.length) :
    ∀ {e : (bassSerreGraph L).E},
      (SerreGraph.Path.darts (bassSerreGraph L) p).getLast? = some e →
      ∃ g₀ g₁ : PlaneAut L,
        vertexRep u g₀ ∧ dartRep e g₁ ∧
        ((g₀ = g₁ ∧ p.length = 1) ∨
         match e with
         | Sum.inl _ => ∃ w : AltWord L false, g₀⁻¹ * g₁ = w.eval
         | Sum.inr _ => ∃ w : AltWord L true, g₀⁻¹ * g₁ = w.eval) := by
  induction p with
  | nil => simp at hne
  | @cons b v q e₂ ih =>
    intro e he
    have he_eq : e = e₂.val := by
      simp only [SerreGraph.Path.darts_cons,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at he
      exact he.symm
    subst he_eq
    cases q with
    | nil =>
      cases he₂ : e₂.val with
      | inl q₂ =>
        obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
        have hu : u = Sum.inl (g₂ : PlaneAut L ⧸ affineSubgroup (Fin 2) L) := by
          rw [← e₂.property.1, he₂]; rfl
        refine ⟨g₂, g₂, ?_, rfl, Or.inl ⟨rfl, rfl⟩⟩
        rw [hu]; rfl
      | inr q₂ =>
        obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
        have hu : u = Sum.inr (g₂ : PlaneAut L ⧸ jonquieresSubgroup L) := by
          rw [← e₂.property.1, he₂]; rfl
        refine ⟨g₂, g₂, ?_, rfl, Or.inl ⟨rfl, rfl⟩⟩
        rw [hu]; rfl
    | @cons a b q' e₁ =>
      have hp' := (SerreGraph.Path.isReduced_cons_cons (bassSerreGraph L) q' e₁ e₂).mp hp
      have hlast₁ : (SerreGraph.Path.darts (bassSerreGraph L) (q'.cons e₁)).getLast? =
          some e₁.val := by
        simp [SerreGraph.Path.darts_cons]
      obtain ⟨g₀, g₁, hu, he₁_rep, hword₁⟩ := ih hp'.1 (by simp) hlast₁
      have hnorev : e₂.val ≠ (bassSerreGraph L).rev e₁.val := hp'.2
      have hmid : (bassSerreGraph L).tgt e₁.val = (bassSerreGraph L).src e₂.val :=
        e₁.property.2.trans e₂.property.1.symm
      cases he₁ : e₁.val with
      | inl q₁ =>
        rw [he₁] at he₁_rep hnorev hmid hword₁
        dsimp only [dartRep] at he₁_rep
        dsimp only at hword₁
        cases he₂ : e₂.val with
        | inl q₂ =>
          rw [he₂] at hmid
          cases hmid
        | inr q₂ =>
          obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
          rw [← he₁_rep] at hnorev hmid
          rw [he₂] at hnorev hmid
          simp only [bassSerreGraph_tgt_inl, bassSerreGraph_src_inr] at hmid
          have hJ : g₁⁻¹ * g₂ ∈ jonquieresSubgroup L := QuotientGroup.eq.mp (Sum.inr.inj hmid)
          have hnotC : g₁⁻¹ * g₂ ∉ interSubgroup L := by
            intro hC
            apply hnorev
            simp only [bassSerreGraph_rev_inl]
            exact congrArg Sum.inr (QuotientGroup.eq.mpr hC).symm
          have hnotA : g₁⁻¹ * g₂ ∉ affineSubgroup (Fin 2) L := fun hA ↦ hnotC ⟨hA, hJ⟩
          refine ⟨g₀, g₂, hu, rfl, Or.inr ?_⟩
          rcases hword₁ with ⟨rfl, -⟩ | ⟨w, hw⟩
          · exact ⟨AltWord.singleJ (g₀⁻¹ * g₂) hJ hnotA, rfl⟩
          · refine ⟨AltWord.snocJ w (g₁⁻¹ * g₂) hJ hnotA, ?_⟩
            change g₀⁻¹ * g₂ = w.eval * (g₁⁻¹ * g₂)
            rw [← hw]
            group
      | inr q₁ =>
        rw [he₁] at he₁_rep hnorev hmid hword₁
        dsimp only [dartRep] at he₁_rep
        dsimp only at hword₁
        cases he₂ : e₂.val with
        | inr q₂ =>
          rw [he₂] at hmid
          cases hmid
        | inl q₂ =>
          obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
          rw [← he₁_rep] at hnorev hmid
          rw [he₂] at hnorev hmid
          simp only [bassSerreGraph_tgt_inr, bassSerreGraph_src_inl] at hmid
          have hA : g₁⁻¹ * g₂ ∈ affineSubgroup (Fin 2) L := QuotientGroup.eq.mp (Sum.inl.inj hmid)
          have hnotC : g₁⁻¹ * g₂ ∉ interSubgroup L := by
            intro hC
            apply hnorev
            simp only [bassSerreGraph_rev_inr]
            exact congrArg Sum.inl (QuotientGroup.eq.mpr hC).symm
          have hnotJ : g₁⁻¹ * g₂ ∉ jonquieresSubgroup L := fun hJ ↦ hnotC ⟨hA, hJ⟩
          refine ⟨g₀, g₂, hu, rfl, Or.inr ?_⟩
          rcases hword₁ with ⟨rfl, -⟩ | ⟨w, hw⟩
          · exact ⟨AltWord.singleA (g₀⁻¹ * g₂) hA hnotJ, rfl⟩
          · refine ⟨AltWord.snocA w (g₁⁻¹ * g₂) hA hnotJ, ?_⟩
            change g₀⁻¹ * g₂ = w.eval * (g₁⁻¹ * g₂)
            rw [← hw]
            group

private lemma bassSerreGraph_isAcyclic (L : Type*) [Field L] :
    (bassSerreGraph L).IsAcyclic := by
  rw [SerreGraph.isAcyclic_iff]
  intro u p hp
  cases p with
  | nil => rfl
  | @cons b _ q e' =>
    exfalso
    have hlast : (SerreGraph.Path.darts (bassSerreGraph L) (q.cons e')).getLast? = some e'.val := by
      simp [SerreGraph.Path.darts_cons]
    obtain ⟨g₀, g₁, hu, he_rep, hword⟩ := reduced_path_to_altWord (q.cons e') hp (by simp) hlast
    rcases hword with ⟨-, hlen⟩ | hword
    · cases q with
      | nil =>
        have hst : (bassSerreGraph L).src e'.val = (bassSerreGraph L).tgt e'.val :=
          e'.property.1.trans e'.property.2.symm
        cases he' : e'.val <;> rw [he'] at hst <;> cases hst
      | cons _ _ =>
        simp only [Quiver.Path.length_cons] at hlen
        omega
    · cases he' : e'.val with
      | inl q₁ =>
        rw [he'] at he_rep hword
        dsimp only [dartRep] at he_rep
        dsimp only at hword
        obtain ⟨w, hw⟩ := hword
        have hu_eq : u = Sum.inr (g₁ : PlaneAut L ⧸ jonquieresSubgroup L) := by
          rw [← e'.property.2, he', ← he_rep]; rfl
        rw [hu_eq] at hu
        have hJ : g₀⁻¹ * g₁ ∈ jonquieresSubgroup L := QuotientGroup.eq.mp hu
        exact AltWord.eval_not_mem_jonquieres w (hw ▸ hJ)
      | inr q₁ =>
        rw [he'] at he_rep hword
        dsimp only [dartRep] at he_rep
        dsimp only at hword
        obtain ⟨w, hw⟩ := hword
        have hu_eq : u = Sum.inl (g₁ : PlaneAut L ⧸ affineSubgroup (Fin 2) L) := by
          rw [← e'.property.2, he', ← he_rep]; rfl
        rw [hu_eq] at hu
        have hA : g₀⁻¹ * g₁ ∈ affineSubgroup (Fin 2) L := QuotientGroup.eq.mp hu
        exact AltWord.eval_not_mem_affine w (hw ▸ hA)

/-- The Bass–Serre graph of `Aut_L(L[X_0, X_1])` is a Serre tree. -/
theorem bassSerreGraph_isTree (L : Type*) [Field L] [CharZero L] : (bassSerreGraph L).IsTree :=
  (SerreGraph.isTree_iff _).mpr ⟨bassSerreGraph_connected L, bassSerreGraph_isAcyclic L⟩

/-! ### 3. Galois action and semidirect product `G`-tree -/

section GaloisTree

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Coefficientwise action of `g : L ≃ₐ[K] L` on `MvPolynomial (Fin 2) L`. -/
noncomputable def coeffMap (g : L ≃ₐ[K] L) :
    MvPolynomial (Fin 2) L ≃+* MvPolynomial (Fin 2) L :=
  MvPolynomial.mapEquiv (Fin 2) g.toRingEquiv

@[simp]
theorem coeffMap_C (g : L ≃ₐ[K] L) (a : L) : coeffMap g (C a) = C (g a) := by
  simp [coeffMap]

@[simp]
theorem coeffMap_X (g : L ≃ₐ[K] L) (i : Fin 2) : coeffMap g (X i) = X i := by
  simp [coeffMap]

@[simp]
theorem coeffMap_symm_C (g : L ≃ₐ[K] L) (a : L) : (coeffMap g).symm (C a) = C (g.symm a) := by
  simp [coeffMap]

@[simp]
theorem coeffMap_symm_X (g : L ≃ₐ[K] L) (i : Fin 2) : (coeffMap g).symm (X i) = X i := by
  simp [coeffMap]

@[simp]
theorem coeffMap_coeff (g : L ≃ₐ[K] L) (p : MvPolynomial (Fin 2) L) (d : Fin 2 →₀ ℕ) :
    (coeffMap g p).coeff d = g (p.coeff d) := by
  simp [coeffMap, MvPolynomial.coeff_map]

@[simp]
theorem coeffMap_one (p : MvPolynomial (Fin 2) L) : coeffMap (1 : L ≃ₐ[K] L) p = p := by
  ext d; simp

@[simp]
theorem coeffMap_mul (g h : L ≃ₐ[K] L) (p : MvPolynomial (Fin 2) L) :
    coeffMap (g * h) p = coeffMap g (coeffMap h p) := by
  ext d; simp

@[simp]
theorem coeffMap_symm_mul (g h : L ≃ₐ[K] L) (p : MvPolynomial (Fin 2) L) :
    (coeffMap (g * h)).symm p = (coeffMap h).symm ((coeffMap g).symm p) := by
  apply (coeffMap (g * h)).injective
  rw [RingEquiv.apply_symm_apply, coeffMap_mul, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply]

@[simp]
theorem totalDegree_coeffMap (g : L ≃ₐ[K] L) (p : MvPolynomial (Fin 2) L) :
    (coeffMap g p).totalDegree = p.totalDegree := by
  have hsupp : (coeffMap g p).support = p.support := by
    ext d
    simp [mem_support_iff, map_eq_zero_iff g g.injective]
  simp [totalDegree, hsupp]

/-- Conjugation of `σ : PlaneAut L` by coefficientwise action of `g : L ≃ₐ[K] L`. -/
noncomputable def conjByGal (g : L ≃ₐ[K] L) (σ : PlaneAut L) : PlaneAut L :=
  AlgEquiv.ofCommutes (((coeffMap g).symm.trans σ.toRingEquiv).trans (coeffMap g)) fun a ↦ by
    change coeffMap g (σ ((coeffMap g).symm (C a))) = C a
    rw [coeffMap_symm_C]
    have hcomm : σ (C (g.symm a)) = C (g.symm a) := σ.commutes (g.symm a)
    rw [hcomm, coeffMap_C, AlgEquiv.apply_symm_apply]

@[simp]
theorem conjByGal_apply (g : L ≃ₐ[K] L) (σ : PlaneAut L) (p : MvPolynomial (Fin 2) L) :
    conjByGal g σ p = coeffMap g (σ ((coeffMap g).symm p)) :=
  rfl

theorem conjByGal_X (g : L ≃ₐ[K] L) (σ : PlaneAut L) (i : Fin 2) :
    conjByGal g σ (X i) = coeffMap g (σ (X i)) := by
  rw [conjByGal_apply, coeffMap_symm_X]

private lemma coeffMap_one_symm (p : MvPolynomial (Fin 2) L) :
    (coeffMap (1 : L ≃ₐ[K] L)).symm p = p := by
  apply (coeffMap (1 : L ≃ₐ[K] L)).injective
  rw [RingEquiv.apply_symm_apply, coeffMap_one]

variable (K L) in
/-- Group homomorphism `(L ≃ₐ[K] L) →* MulAut (PlaneAut L)` given by coefficient conjugation. -/
noncomputable def galAutAction :
    (L ≃ₐ[K] L) →* MulAut (PlaneAut L) where
  toFun g :=
    { toFun := conjByGal g
      invFun := conjByGal g⁻¹
      left_inv := fun σ ↦ by
        apply AlgEquiv.ext; intro p
        change coeffMap g⁻¹ (coeffMap g (σ ((coeffMap g).symm ((coeffMap g⁻¹).symm p)))) = σ p
        rw [← coeffMap_mul, inv_mul_cancel, coeffMap_one, ← coeffMap_symm_mul, inv_mul_cancel,
          coeffMap_one_symm]
      right_inv := fun σ ↦ by
        apply AlgEquiv.ext; intro p
        change coeffMap g (coeffMap g⁻¹ (σ ((coeffMap g⁻¹).symm ((coeffMap g).symm p)))) = σ p
        rw [← coeffMap_mul, mul_inv_cancel, coeffMap_one, ← coeffMap_symm_mul, mul_inv_cancel,
          coeffMap_one_symm]
      map_mul' := fun σ τ ↦ by
        apply AlgEquiv.ext; intro p
        change coeffMap g (σ (τ ((coeffMap g).symm p))) =
          coeffMap g (σ ((coeffMap g).symm (coeffMap g (τ ((coeffMap g).symm p)))))
        rw [RingEquiv.symm_apply_apply] }
  map_one' := by
    apply MulEquiv.ext; intro σ; apply AlgEquiv.ext; intro p
    change coeffMap (1 : L ≃ₐ[K] L) (σ ((coeffMap (1 : L ≃ₐ[K] L)).symm p)) = σ p
    rw [coeffMap_one_symm, coeffMap_one]
  map_mul' g h := by
    apply MulEquiv.ext; intro σ; apply AlgEquiv.ext; intro p
    change coeffMap (g * h) (σ ((coeffMap (g * h)).symm p)) =
      coeffMap g (coeffMap h (σ ((coeffMap h).symm ((coeffMap g).symm p))))
    rw [coeffMap_mul, coeffMap_symm_mul]

@[simp]
theorem galAutAction_apply (g : L ≃ₐ[K] L) (σ : PlaneAut L) :
    galAutAction K L g σ = conjByGal g σ :=
  rfl

theorem conjByGal_mem_affine (g : L ≃ₐ[K] L) {σ : PlaneAut L}
    (hσ : σ ∈ affineSubgroup (Fin 2) L) : conjByGal g σ ∈ affineSubgroup (Fin 2) L := by
  rw [mem_affineSubgroup_iff_totalDegree_le_one] at hσ ⊢
  rw [conjByGal_X, conjByGal_X, totalDegree_coeffMap, totalDegree_coeffMap]
  exact hσ

theorem conjByGal_mem_jonquieres (g : L ≃ₐ[K] L) {σ : PlaneAut L}
    (hσ : σ ∈ jonquieresSubgroup L) : conjByGal g σ ∈ jonquieresSubgroup L := by
  rw [mem_jonquieresSubgroup_iff] at hσ ⊢
  obtain ⟨a, b, c, P, h0, h1⟩ := hσ
  refine ⟨Units.map g.toRingHom.toMonoidHom a, Units.map g.toRingHom.toMonoidHom b,
    g c, P.map g.toRingHom, ?_, ?_⟩
  · rw [conjByGal_X, h0, map_add, map_mul, coeffMap_C, coeffMap_X]
    congr 1
    clear h0 h1
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.map_add, map_add, hp, hq]
    | monomial n r =>
      simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, algebraMap_eq,
        map_mul, map_pow, coeffMap_C, coeffMap_X]
      rfl
  · rw [conjByGal_X, h1, map_add, map_mul, coeffMap_C, coeffMap_X, coeffMap_C]
    rfl

theorem conjByGal_mem_inter (g : L ≃ₐ[K] L) {σ : PlaneAut L}
    (hσ : σ ∈ interSubgroup L) : conjByGal g σ ∈ interSubgroup L :=
  ⟨conjByGal_mem_affine g hσ.1, conjByGal_mem_jonquieres g hσ.2⟩

/-- Action of `x : PlaneAut L ⋊ Gal(L/K)` on cosets `PlaneAut L ⧸ H` for a `Gal`-stable
subgroup `H`. -/
noncomputable def semidirectCosetEquiv {H : Subgroup (PlaneAut L)}
    (hH : ∀ g : L ≃ₐ[K] L, ∀ σ ∈ H, conjByGal g σ ∈ H)
    (x : PlaneAut L ⋊[galAutAction K L] (L ≃ₐ[K] L)) :
    (PlaneAut L ⧸ H) ≃ (PlaneAut L ⧸ H) where
  toFun := Quotient.lift (fun τ : PlaneAut L ↦
      ((x.left * conjByGal x.right τ : PlaneAut L) : PlaneAut L ⧸ H)) fun τ₁ τ₂ h ↦ by
    apply QuotientGroup.eq.mpr
    have hmem : τ₁⁻¹ * τ₂ ∈ H := QuotientGroup.leftRel_apply.mp h
    have hconj : conjByGal x.right (τ₁⁻¹ * τ₂) ∈ H := hH x.right _ hmem
    have hmul : conjByGal x.right (τ₁⁻¹ * τ₂) =
        conjByGal x.right τ₁⁻¹ * conjByGal x.right τ₂ :=
      (galAutAction K L x.right).map_mul τ₁⁻¹ τ₂
    have hinv : conjByGal x.right τ₁⁻¹ = (conjByGal x.right τ₁)⁻¹ :=
      (galAutAction K L x.right).map_inv τ₁
    have heq : (x.left * conjByGal x.right τ₁)⁻¹ * (x.left * conjByGal x.right τ₂) =
        conjByGal x.right (τ₁⁻¹ * τ₂) := by
      rw [hmul, hinv]; group
    rw [heq]; exact hconj
  invFun := Quotient.lift (fun τ : PlaneAut L ↦
      ((x⁻¹.left * conjByGal x⁻¹.right τ : PlaneAut L) : PlaneAut L ⧸ H)) fun τ₁ τ₂ h ↦ by
    apply QuotientGroup.eq.mpr
    have hmem : τ₁⁻¹ * τ₂ ∈ H := QuotientGroup.leftRel_apply.mp h
    have hconj : conjByGal x⁻¹.right (τ₁⁻¹ * τ₂) ∈ H := hH x⁻¹.right _ hmem
    have hmul : conjByGal x⁻¹.right (τ₁⁻¹ * τ₂) =
        conjByGal x⁻¹.right τ₁⁻¹ * conjByGal x⁻¹.right τ₂ :=
      (galAutAction K L x⁻¹.right).map_mul τ₁⁻¹ τ₂
    have hinv : conjByGal x⁻¹.right τ₁⁻¹ = (conjByGal x⁻¹.right τ₁)⁻¹ :=
      (galAutAction K L x⁻¹.right).map_inv τ₁
    have heq : (x⁻¹.left * conjByGal x⁻¹.right τ₁)⁻¹ * (x⁻¹.left * conjByGal x⁻¹.right τ₂) =
        conjByGal x⁻¹.right (τ₁⁻¹ * τ₂) := by
      rw [hmul, hinv]; group
    rw [heq]; exact hconj
  left_inv q := Quotient.inductionOn q fun τ ↦ by
    change ((x⁻¹.left * conjByGal x⁻¹.right (x.left * conjByGal x.right τ) : PlaneAut L) :
      PlaneAut L ⧸ H) = (τ : PlaneAut L ⧸ H)
    congr 1
    have h1 : x⁻¹.left = galAutAction K L x.right⁻¹ x.left⁻¹ := rfl
    have h2 : x⁻¹.right = x.right⁻¹ := rfl
    rw [h1, h2]
    change galAutAction K L x.right⁻¹ x.left⁻¹ *
      galAutAction K L x.right⁻¹ (x.left * galAutAction K L x.right τ) = τ
    rw [← (galAutAction K L x.right⁻¹).map_mul, inv_mul_cancel_left]
    change (galAutAction K L x.right⁻¹ * galAutAction K L x.right) τ = τ
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  right_inv q := Quotient.inductionOn q fun τ ↦ by
    change ((x.left * conjByGal x.right (x⁻¹.left * conjByGal x⁻¹.right τ) : PlaneAut L) :
      PlaneAut L ⧸ H) = (τ : PlaneAut L ⧸ H)
    congr 1
    have h1 : x⁻¹.left = galAutAction K L x.right⁻¹ x.left⁻¹ := rfl
    have h2 : x⁻¹.right = x.right⁻¹ := rfl
    rw [h1, h2]
    change x.left * galAutAction K L x.right
      (galAutAction K L x.right⁻¹ x.left⁻¹ * galAutAction K L x.right⁻¹ τ) = τ
    rw [← (galAutAction K L x.right⁻¹).map_mul]
    have hcomp : galAutAction K L x.right (galAutAction K L x.right⁻¹ (x.left⁻¹ * τ)) =
        (galAutAction K L x.right * galAutAction K L x.right⁻¹) (x.left⁻¹ * τ) := rfl
    rw [hcomp, ← map_mul, mul_inv_cancel, map_one]
    simp

variable (K L) in
/-- The semidirect product `Aut_L(L[X_0, X_1]) ⋊ Gal(L/K)` acts on `bassSerreGraph L`
without inversions, forming a `TauCeti.GTree`. -/
noncomputable def bassSerreTree [CharZero L] :
    GTree (PlaneAut L ⋊[galAutAction K L] (L ≃ₐ[K] L)) where
  toSerreGraph := bassSerreGraph L
  isTree := bassSerreGraph_isTree L
  action :=
    { toFun := fun x ↦
        { equivV := Equiv.sumCongr
            (semidirectCosetEquiv (fun g _ h ↦ conjByGal_mem_affine g h) x)
            (semidirectCosetEquiv (fun g _ h ↦ conjByGal_mem_jonquieres g h) x)
          equivE := Equiv.sumCongr
            (semidirectCosetEquiv (fun g _ h ↦ conjByGal_mem_inter g h) x)
            (semidirectCosetEquiv (fun g _ h ↦ conjByGal_mem_inter g h) x)
          map_src := fun e ↦ by
            cases e with
            | inl q => exact Quotient.inductionOn q fun _ ↦ rfl
            | inr q => exact Quotient.inductionOn q fun _ ↦ rfl
          map_rev := fun e ↦ by cases e <;> rfl }
      map_one' := by
        have hone : ∀ τ : PlaneAut L, (1 : PlaneAut L) * conjByGal (1 : L ≃ₐ[K] L) τ = τ :=
          fun τ ↦ by
            change (1 : PlaneAut L) * galAutAction K L 1 τ = τ
            rw [map_one, one_mul]; rfl
        apply SerreGraph.Iso.ext
        · intro v
          cases v with
          | inl q =>
            refine Quotient.inductionOn q fun τ ↦ ?_
            change Sum.inl (QuotientGroup.mk
              ((1 : PlaneAut L) * conjByGal (1 : L ≃ₐ[K] L) τ) :
                PlaneAut L ⧸ affineSubgroup (Fin 2) L) =
              Sum.inl (QuotientGroup.mk τ : PlaneAut L ⧸ affineSubgroup (Fin 2) L)
            rw [hone]
          | inr q =>
            refine Quotient.inductionOn q fun τ ↦ ?_
            change Sum.inr (QuotientGroup.mk
              ((1 : PlaneAut L) * conjByGal (1 : L ≃ₐ[K] L) τ) :
                PlaneAut L ⧸ jonquieresSubgroup L) =
              Sum.inr (QuotientGroup.mk τ : PlaneAut L ⧸ jonquieresSubgroup L)
            rw [hone]
        · intro e
          cases e with
          | inl q =>
            refine Quotient.inductionOn q fun τ ↦ ?_
            change Sum.inl (QuotientGroup.mk
              ((1 : PlaneAut L) * conjByGal (1 : L ≃ₐ[K] L) τ) :
                PlaneAut L ⧸ interSubgroup L) =
              Sum.inl (QuotientGroup.mk τ : PlaneAut L ⧸ interSubgroup L)
            rw [hone]
          | inr q =>
            refine Quotient.inductionOn q fun τ ↦ ?_
            change Sum.inr (QuotientGroup.mk
              ((1 : PlaneAut L) * conjByGal (1 : L ≃ₐ[K] L) τ) :
                PlaneAut L ⧸ interSubgroup L) =
              Sum.inr (QuotientGroup.mk τ : PlaneAut L ⧸ interSubgroup L)
            rw [hone]
      map_mul' := fun x y ↦ by
        have hmul : ∀ τ : PlaneAut L,
            (x * y).left * conjByGal (x * y).right τ =
              x.left * conjByGal x.right (y.left * conjByGal y.right τ) := fun τ ↦ by
          change (x.left * galAutAction K L x.right y.left) *
            galAutAction K L (x.right * y.right) τ =
            x.left * galAutAction K L x.right (y.left * galAutAction K L y.right τ)
          rw [(galAutAction K L x.right).map_mul, map_mul, mul_assoc]; rfl
        apply SerreGraph.Iso.ext
        · intro v
          cases v with
          | inl q =>
            refine Quotient.inductionOn q fun τ ↦ ?_
            change Sum.inl (QuotientGroup.mk
              ((x * y).left * conjByGal (x * y).right τ) :
                PlaneAut L ⧸ affineSubgroup (Fin 2) L) =
              Sum.inl (QuotientGroup.mk
                (x.left * conjByGal x.right (y.left * conjByGal y.right τ)) :
                PlaneAut L ⧸ affineSubgroup (Fin 2) L)
            rw [hmul]
          | inr q =>
            refine Quotient.inductionOn q fun τ ↦ ?_
            change Sum.inr (QuotientGroup.mk
              ((x * y).left * conjByGal (x * y).right τ) :
                PlaneAut L ⧸ jonquieresSubgroup L) =
              Sum.inr (QuotientGroup.mk
                (x.left * conjByGal x.right (y.left * conjByGal y.right τ)) :
                PlaneAut L ⧸ jonquieresSubgroup L)
            rw [hmul]
        · intro e
          cases e with
          | inl q =>
            refine Quotient.inductionOn q fun τ ↦ ?_
            change Sum.inl (QuotientGroup.mk
              ((x * y).left * conjByGal (x * y).right τ) :
                PlaneAut L ⧸ interSubgroup L) =
              Sum.inl (QuotientGroup.mk
                (x.left * conjByGal x.right (y.left * conjByGal y.right τ)) :
                PlaneAut L ⧸ interSubgroup L)
            rw [hmul]
          | inr q =>
            refine Quotient.inductionOn q fun τ ↦ ?_
            change Sum.inr (QuotientGroup.mk
              ((x * y).left * conjByGal (x * y).right τ) :
                PlaneAut L ⧸ interSubgroup L) =
              Sum.inr (QuotientGroup.mk
                (x.left * conjByGal x.right (y.left * conjByGal y.right τ)) :
                PlaneAut L ⧸ interSubgroup L)
            rw [hmul] }
  action_smul_ne_rev x e := by
    cases e with
    | inl q =>
      change Sum.inl _ ≠ Sum.inr q
      exact Sum.inl_ne_inr
    | inr q =>
      change Sum.inr _ ≠ Sum.inl q
      exact Sum.inr_ne_inl

@[simp]
theorem bassSerreTree_action_inl [CharZero L]
    (x : PlaneAut L ⋊[galAutAction K L] (L ≃ₐ[K] L))
    (τ : PlaneAut L) :
    ((bassSerreTree K L).action x).equivV
      (Sum.inl (QuotientGroup.mk τ : PlaneAut L ⧸ affineSubgroup (Fin 2) L)) =
      Sum.inl (QuotientGroup.mk (x.left * conjByGal x.right τ) :
        PlaneAut L ⧸ affineSubgroup (Fin 2) L) :=
  rfl

@[simp]
theorem bassSerreTree_action_inr [CharZero L]
    (x : PlaneAut L ⋊[galAutAction K L] (L ≃ₐ[K] L))
    (τ : PlaneAut L) :
    ((bassSerreTree K L).action x).equivV
      (Sum.inr (QuotientGroup.mk τ : PlaneAut L ⧸ jonquieresSubgroup L)) =
      Sum.inr (QuotientGroup.mk (x.left * conjByGal x.right τ) :
        PlaneAut L ⧸ jonquieresSubgroup L) :=
  rfl

end GaloisTree

end BassSerreTree

end MvPolynomial.PlaneFormDescent

module

public import PaperLib.RingTheory.BigCohenMacaulay.AlgebraModification

import Mathlib.RingTheory.Finiteness.Basic

/-!
# Extracting Finite Modification Witnesses from the Colimit

This file complements `AlgebraModification` by proving `exists_modWitness_of_one_mem_colimMod`:
if `(1 : ColimMod R x B₀) ∈ Ideal.ofList x • ⊤`, then there exists a finite triangular
modification witness `w : ModWitness R x B₀`.

The proof descends one step at a time along the tower `IterModRing R x B₀ n`: any
`ModWitness R x (AllMod R x B)` pulls back to a `ModWitness R x B` by prepending the finitely
many `BadRel`s used to represent its defining identities modulo `allModIdeal R x B`.

## References

* Weiheng Xia, *The Auslander--Reiten conjecture for quantum complete intersections*,
  arXiv:2609.24007 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace AlgebraModification

section WitnessExtraction

private lemma exists_finset_badRel_eq {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B]
    {g : MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B}
    (hg : Ideal.Quotient.mk (allModIdeal R x B) g = 0) :
    ∃ (F : Finset (BadRel R x B))
      (c : BadRel R x B → MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B),
      g = ∑ b ∈ F, c b * badRelPoly x b := by
  classical
  have hg' : g ∈ allModIdeal R x B := Ideal.Quotient.eq_zero_iff_mem.mp hg
  change g ∈ Ideal.span (Set.range (badRelPoly x (B := B))) at hg'
  rw [Ideal.span, Submodule.mem_span_set] at hg'
  obtain ⟨c, hc_supp, hc_sum⟩ := hg'
  let bFn : c.support → BadRel R x B := fun f ↦ Classical.choose (hc_supp f.property)
  have hbFn : ∀ f : c.support, badRelPoly x (bFn f) = f.val :=
    fun f ↦ Classical.choose_spec (hc_supp f.property)
  refine ⟨Finset.univ.image bFn, fun r ↦ ∑ f : c.support with bFn f = r, c f.val, ?_⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.image bFn) (g := bFn)
    (fun f _ ↦ Finset.mem_image_of_mem bFn (Finset.mem_univ f))
    (fun f ↦ c f.val * badRelPoly x (bFn f))
  have horig : (∑ f : c.support, c f.val * badRelPoly x (bFn f)) = g := by
    rw [← hc_sum, Finsupp.sum, ← Finset.sum_coe_sort c.support]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [hbFn f, smul_eq_mul]
  rw [← horig, ← hfib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [(Finset.mem_filter.mp hf).2]

private lemma eq_sum_mul_C_of_coeff_eq {σ : Type} {P : Type u} [CommRing P]
    {ι : Type u} [DecidableEq ι] (S : Finset ι) (Q : MvPolynomial σ P)
    (F : (σ →₀ ℕ) → Finset ι) (c : (σ →₀ ℕ) → ι → P) (f : ι → P)
    (hF : ∀ α ∈ Q.support, F α ⊆ S)
    (hc : ∀ α ∈ Q.support, Q.coeff α = ∑ b ∈ F α, c α b * f b) :
    Q = ∑ b ∈ S,
      (∑ α ∈ Q.support, if b ∈ F α then MvPolynomial.monomial α (c α b) else 0) *
        MvPolynomial.C (f b) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum Q]
  have h1 : ∀ α ∈ Q.support, MvPolynomial.monomial α (Q.coeff α) =
      ∑ b ∈ S, (if b ∈ F α then MvPolynomial.monomial α (c α b) else 0) *
        MvPolynomial.C (f b) := by
    intro α hα
    rw [hc α hα, map_sum]
    conv_lhs => rw [← Finset.inter_eq_right.mpr (hF α hα), ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b ∈ F α
    · simp only [hb, ↓reduceIte, MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial,
        add_zero]
    · simp [hb]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul]

private noncomputable def liftPolyAllMod {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B] {σ : Type}
    (Q : MvPolynomial σ (AllMod R x B)) :
    MvPolynomial σ (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B) :=
  ∑ α ∈ Q.support,
    MvPolynomial.monomial α (Classical.choose (Ideal.Quotient.mk_surjective (Q.coeff α)))

private lemma map_liftPolyAllMod {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B] {σ : Type}
    (Q : MvPolynomial σ (AllMod R x B)) :
    MvPolynomial.map (Ideal.Quotient.mk (allModIdeal R x B)) (liftPolyAllMod Q) = Q := by
  classical
  rw [liftPolyAllMod, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum Q]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.map_monomial, Classical.choose_spec (Ideal.Quotient.mk_surjective (Q.coeff α))]

section LiftHelpers

variable {R : Type u} [CommRing R] {x : List R} {B : Type u} [CommRing B] [Algebra R B]

private lemma algebraMap_allMod_eq_mk_C (r : R) :
    algebraMap R (AllMod R x B) r =
      Ideal.Quotient.mk (allModIdeal R x B) (MvPolynomial.C (algebraMap R B r)) := by
  rw [← toAllMod_apply, AlgHom.commutes]

private noncomputable def diffStep (w : ModWitness R x (AllMod R x B)) (t : Fin w.len) :
    MvPolynomial (VarIdx w.idx t.val (le_of_lt t.isLt))
      (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B) :=
  MvPolynomial.C (MvPolynomial.C (algebraMap R B x[w.idx t])) * liftPolyAllMod (w.stepA t) -
    ∑ j : Fin (w.idx t).val,
      MvPolynomial.C
          (MvPolynomial.C (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩))) *
        liftPolyAllMod (w.stepR t j) -
    ∑ s : Fin t.val,
      liftPolyAllMod (w.stepH t s) *
        (MvPolynomial.rename
            (varLift w.idx (hs := le_of_lt (lt_trans s.isLt t.isLt)) (ht := le_of_lt t.isLt)
              (le_of_lt s.isLt))
            (liftPolyAllMod (w.stepA ⟨s.val, lt_trans s.isLt t.isLt⟩)) -
          ∑ j : Fin (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).val,
            MvPolynomial.C
                (MvPolynomial.C
                  (algebraMap R B
                    (x.get ⟨j.val, lt_trans j.isLt
                      (w.idx ⟨s.val, lt_trans s.isLt t.isLt⟩).isLt⟩))) *
              MvPolynomial.X ⟨s, j⟩)

private lemma diffStep_coeff_eq_zero (w : ModWitness R x (AllMod R x B)) (t : Fin w.len)
    (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) :
    Ideal.Quotient.mk (allModIdeal R x B) ((diffStep w t).coeff α) = 0 := by
  have hmap : MvPolynomial.map (Ideal.Quotient.mk (allModIdeal R x B)) (diffStep w t) = 0 := by
    simp only [diffStep, map_sub, map_mul, map_sum, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.map_rename, map_liftPolyAllMod, ← algebraMap_allMod_eq_mk_C]
    rw [w.stepEq t, sub_self]
  rw [← MvPolynomial.coeff_map, hmap]
  simp

private noncomputable def diffSol (w : ModWitness R x (AllMod R x B)) :
    MvPolynomial (VarIdx w.idx w.len (le_refl w.len))
      (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B) :=
  (1 : MvPolynomial _ (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B)) -
    ∑ k : Fin x.length,
      MvPolynomial.C (MvPolynomial.C (algebraMap R B x[k])) * liftPolyAllMod (w.solQ k) -
    ∑ t : Fin w.len,
      liftPolyAllMod (w.solK t) *
        (MvPolynomial.rename
            (varLift w.idx (hs := le_of_lt t.isLt) (ht := le_refl w.len) (le_of_lt t.isLt))
            (liftPolyAllMod (w.stepA t)) -
          ∑ j : Fin (w.idx t).val,
            MvPolynomial.C
                (MvPolynomial.C
                  (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩))) *
              MvPolynomial.X ⟨t, j⟩)

private lemma diffSol_coeff_eq_zero (w : ModWitness R x (AllMod R x B))
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) :
    Ideal.Quotient.mk (allModIdeal R x B) ((diffSol w).coeff α) = 0 := by
  have hmap : MvPolynomial.map (Ideal.Quotient.mk (allModIdeal R x B)) (diffSol w) = 0 := by
    simp only [diffSol, map_sub, map_one, map_mul, map_sum, MvPolynomial.map_C,
      MvPolynomial.map_X, MvPolynomial.map_rename, map_liftPolyAllMod,
      ← algebraMap_allMod_eq_mk_C]
    rw [w.solEq, sub_self]
  rw [← MvPolynomial.coeff_map, hmap]
  simp

private noncomputable def liftFstep (w : ModWitness R x (AllMod R x B)) (t : Fin w.len)
    (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) : Finset (BadRel R x B) :=
  Classical.choose (exists_finset_badRel_eq (diffStep_coeff_eq_zero w t α))

private noncomputable def liftCstep (w : ModWitness R x (AllMod R x B)) (t : Fin w.len)
    (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) :
    BadRel R x B → MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B :=
  Classical.choose (Classical.choose_spec (exists_finset_badRel_eq (diffStep_coeff_eq_zero w t α)))

private lemma liftStep_rep (w : ModWitness R x (AllMod R x B)) (t : Fin w.len)
    (α : VarIdx w.idx t.val (le_of_lt t.isLt) →₀ ℕ) :
    (diffStep w t).coeff α = ∑ b ∈ liftFstep w t α, liftCstep w t α b * badRelPoly x b :=
  Classical.choose_spec
    (Classical.choose_spec (exists_finset_badRel_eq (diffStep_coeff_eq_zero w t α)))

private noncomputable def liftFsol (w : ModWitness R x (AllMod R x B))
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) : Finset (BadRel R x B) :=
  Classical.choose (exists_finset_badRel_eq (diffSol_coeff_eq_zero w α))

private noncomputable def liftCsol (w : ModWitness R x (AllMod R x B))
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) :
    BadRel R x B → MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B :=
  Classical.choose (Classical.choose_spec (exists_finset_badRel_eq (diffSol_coeff_eq_zero w α)))

private lemma liftSol_rep (w : ModWitness R x (AllMod R x B))
    (α : VarIdx w.idx w.len (le_refl w.len) →₀ ℕ) :
    (diffSol w).coeff α = ∑ b ∈ liftFsol w α, liftCsol w α b * badRelPoly x b :=
  Classical.choose_spec
    (Classical.choose_spec (exists_finset_badRel_eq (diffSol_coeff_eq_zero w α)))

private noncomputable def liftS (w : ModWitness R x (AllMod R x B)) : Finset (BadRel R x B) :=
  let _ := Classical.decEq (BadRel R x B)
  (Finset.univ.biUnion fun t : Fin w.len ↦ (diffStep w t).support.biUnion (liftFstep w t)) ∪
    (diffSol w).support.biUnion (liftFsol w)

private noncomputable def liftM (w : ModWitness R x (AllMod R x B)) : ℕ :=
  (liftS w).card

private noncomputable def liftE (w : ModWitness R x (AllMod R x B)) :
    Fin (liftM w) ≃ liftS w :=
  (liftS w).equivFin.symm

private noncomputable def liftIdx (w : ModWitness R x (AllMod R x B)) :
    Fin (liftM w + w.len) → Fin x.length := fun i ↦
  if hi : i.val < liftM w then ((liftE w) ⟨i.val, hi⟩).val.idx
  else w.idx ⟨i.val - liftM w, by omega⟩

private lemma liftIdx_lt (w : ModWitness R x (AllMod R x B)) (i : Fin (liftM w)) :
    liftIdx w ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ =
      ((liftE w) i).val.idx := by
  simp only [liftIdx, i.isLt, dite_true]

private lemma liftIdx_ge (w : ModWitness R x (AllMod R x B)) {i : ℕ}
    (hi : i < liftM w + w.len) (him : ¬ i < liftM w) :
    liftIdx w ⟨i, hi⟩ = w.idx ⟨i - liftM w, by omega⟩ := by
  simp only [liftIdx, him, dite_false]

private noncomputable def liftEv (w : ModWitness R x (AllMod R x B)) :
    MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B →+*
      MvPolynomial (VarIdx (liftIdx w) (liftM w) (Nat.le_add_right _ _)) B := by
  classical
  exact MvPolynomial.eval₂Hom MvPolynomial.C fun v ↦
    if hv : v.1 ∈ liftS w then
      let i₀ : Fin (liftM w) := (liftE w).symm ⟨v.1, hv⟩
      have hidx : v.1.idx =
          liftIdx w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩ := by
        have he0 : ((liftE w) i₀).val = v.1 :=
          congrArg Subtype.val ((liftE w).apply_symm_apply ⟨v.1, hv⟩)
        rw [liftIdx_lt w i₀, he0]
      MvPolynomial.X ⟨⟨i₀.val, i₀.isLt⟩, Fin.cast (congrArg Fin.val hidx) v.2⟩
    else 0

private lemma liftEv_C (w : ModWitness R x (AllMod R x B)) (b : B) :
    liftEv w (MvPolynomial.C b) = MvPolynomial.C b := by
  dsimp only [liftEv]
  exact MvPolynomial.eval₂_C _ _ b

private lemma liftEv_X (w : ModWitness R x (AllMod R x B)) (i₀ : Fin (liftM w))
    (j : Fin ((liftE w) i₀).val.idx.val) :
    liftEv w (MvPolynomial.X ⟨((liftE w) i₀).val, j⟩) =
      MvPolynomial.X ⟨⟨i₀.val, i₀.isLt⟩,
        Fin.cast (congrArg Fin.val (liftIdx_lt w i₀).symm) j⟩ := by
  dsimp only [liftEv]
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  simp only [((liftE w) i₀).property, dite_true]
  congr 1
  refine Sigma.ext (Fin.ext (congrArg Fin.val ((liftE w).symm_apply_apply i₀))) ?_
  refine (Fin.heq_ext_iff ?_).mpr rfl
  exact congrArg Fin.val (congrArg (fun k : Fin (liftM w) ↦
    liftIdx w ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)
    ((liftE w).symm_apply_apply i₀))

private noncomputable def liftPhi (w : ModWitness R x (AllMod R x B)) (k n : ℕ)
    (hk : k ≤ w.len) (hn : n ≤ liftM w + w.len) (hmk : liftM w + k ≤ n) :
    MvPolynomial (VarIdx w.idx k hk)
        (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B) →+*
      MvPolynomial (VarIdx (liftIdx w) n hn) B :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.rename
        (varLift (liftIdx w) (hs := Nat.le_add_right _ _) (ht := hn) (by omega))).toRingHom.comp
      (liftEv w))
    fun ⟨u, j⟩ ↦
      have hmu : liftM w + u.val < liftM w + w.len := by have := u.isLt; omega
      have hidx : w.idx ⟨u.val, lt_of_lt_of_le u.isLt hk⟩ =
          liftIdx w ⟨liftM w + u.val, hmu⟩ := by
        rw [liftIdx_ge w hmu (by omega)]
        congr 1
        ext
        dsimp only
        omega
      MvPolynomial.X ⟨⟨liftM w + u.val, by have := u.isLt; omega⟩,
        Fin.cast (congrArg Fin.val hidx) j⟩

private lemma liftPhi_C_alg (w : ModWitness R x (AllMod R x B)) (k n : ℕ)
    (hk : k ≤ w.len) (hn : n ≤ liftM w + w.len) (hmk : liftM w + k ≤ n) (r : R) :
    liftPhi w k n hk hn hmk (MvPolynomial.C (MvPolynomial.C (algebraMap R B r))) =
      MvPolynomial.C (algebraMap R B r) := by
  simp [liftPhi, liftEv_C]

private lemma liftPhi_rename (w : ModWitness R x (AllMod R x B))
    (s t n₁ n₂ : ℕ) (hs : s ≤ w.len) (ht : t ≤ w.len) (hst : s ≤ t)
    (hn₁ : n₁ ≤ liftM w + w.len) (hn₂ : n₂ ≤ liftM w + w.len) (hn₁₂ : n₁ ≤ n₂)
    (h1 : liftM w + s ≤ n₁) (h2 : liftM w + t ≤ n₂)
    (Q : MvPolynomial (VarIdx w.idx s hs)
      (MvPolynomial (Σ b : BadRel R x B, Fin b.idx.val) B)) :
    liftPhi w t n₂ ht hn₂ h2
        (MvPolynomial.rename (varLift w.idx (hs := hs) (ht := ht) hst) Q) =
      MvPolynomial.rename (varLift (liftIdx w) (hs := hn₁) (ht := hn₂) hn₁₂)
        (liftPhi w s n₁ hs hn₁ h1 Q) := by
  have hcomp :
      (liftPhi w t n₂ ht hn₂ h2).comp
        (MvPolynomial.rename (varLift w.idx (hs := hs) (ht := ht) hst)).toRingHom =
      (MvPolynomial.rename
        (varLift (liftIdx w) (hs := hn₁) (ht := hn₂) hn₁₂)).toRingHom.comp
        (liftPhi w s n₁ hs hn₁ h1) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_C, liftPhi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
        MvPolynomial.rename_rename]
      congr 1
    · rintro ⟨u, j⟩
      rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
      simp only [liftPhi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
        MvPolynomial.rename_X]
      rfl
  exact congrArg (fun φ : _ →+* _ ↦ φ Q) hcomp

private noncomputable def liftStepA (w : ModWitness R x (AllMod R x B))
    (i : Fin (liftM w + w.len)) :
    MvPolynomial (VarIdx (liftIdx w) i.val (le_of_lt i.isLt)) B :=
  if hi : i.val < liftM w then
    MvPolynomial.C ((liftE w) ⟨i.val, hi⟩).val.elem
  else
    let t : Fin w.len := ⟨i.val - liftM w, by omega⟩
    liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (by dsimp [t]; omega)
      (liftPolyAllMod (w.stepA t))

private noncomputable def liftStepR (w : ModWitness R x (AllMod R x B))
    (i : Fin (liftM w + w.len)) (j : Fin (liftIdx w i).val) :
    MvPolynomial (VarIdx (liftIdx w) i.val (le_of_lt i.isLt)) B :=
  if hi : i.val < liftM w then
    have hidx : (liftIdx w i).val = ((liftE w) ⟨i.val, hi⟩).val.idx.val :=
      congrArg Fin.val (liftIdx_lt w ⟨i.val, hi⟩)
    MvPolynomial.C (((liftE w) ⟨i.val, hi⟩).val.coeffs (Fin.cast hidx j))
  else
    let t : Fin w.len := ⟨i.val - liftM w, by omega⟩
    have hidx : (liftIdx w i).val = (w.idx t).val := by
      rw [show i = ⟨i.val, i.isLt⟩ from rfl, liftIdx_ge w i.isLt hi]
    liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (by dsimp [t]; omega)
      (liftPolyAllMod (w.stepR t (Fin.cast hidx j)))

private noncomputable def liftStepH (w : ModWitness R x (AllMod R x B))
    (i : Fin (liftM w + w.len)) (s : Fin i.val) :
    MvPolynomial (VarIdx (liftIdx w) i.val (le_of_lt i.isLt)) B := by
  classical
  exact if hi : i.val < liftM w then 0
  else
    let t : Fin w.len := ⟨i.val - liftM w, by omega⟩
    if hs : s.val < liftM w then
      liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (by dsimp [t]; omega)
        (∑ α ∈ (diffStep w t).support,
          if ((liftE w) ⟨s.val, hs⟩).val ∈ liftFstep w t α then
            MvPolynomial.monomial α (liftCstep w t α ((liftE w) ⟨s.val, hs⟩).val)
          else 0)
    else
      let u : Fin t.val := ⟨s.val - liftM w, by dsimp [t]; omega⟩
      liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (by dsimp [t]; omega)
        (liftPolyAllMod (w.stepH t u))

private noncomputable def liftSolQ (w : ModWitness R x (AllMod R x B)) (k : Fin x.length) :
    MvPolynomial (VarIdx (liftIdx w) (liftM w + w.len) (le_refl _)) B :=
  liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _)
    (liftPolyAllMod (w.solQ k))

private noncomputable def liftSolK (w : ModWitness R x (AllMod R x B))
    (s : Fin (liftM w + w.len)) :
    MvPolynomial (VarIdx (liftIdx w) (liftM w + w.len) (le_refl _)) B := by
  classical
  exact if hs : s.val < liftM w then
    liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _)
      (∑ α ∈ (diffSol w).support,
        if ((liftE w) ⟨s.val, hs⟩).val ∈ liftFsol w α then
          MvPolynomial.monomial α (liftCsol w α ((liftE w) ⟨s.val, hs⟩).val)
        else 0)
  else
    let t : Fin w.len := ⟨s.val - liftM w, by omega⟩
    liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _)
      (liftPolyAllMod (w.solK t))

private lemma liftRel_eval (w : ModWitness R x (AllMod R x B))
    (n : ℕ) (hn : n ≤ liftM w + w.len) (hm : liftM w ≤ n) (i₀ : Fin (liftM w)) :
    MvPolynomial.rename
        (varLift (liftIdx w)
          (hs := le_of_lt (Nat.lt_of_lt_of_le (lt_of_lt_of_le i₀.isLt hm) hn))
          (ht := hn) (le_of_lt (lt_of_lt_of_le i₀.isLt hm)))
        (liftStepA w ⟨i₀.val, Nat.lt_of_lt_of_le (lt_of_lt_of_le i₀.isLt hm) hn⟩) -
      ∑ j : Fin (liftIdx w ⟨i₀.val,
          Nat.lt_of_lt_of_le (lt_of_lt_of_le i₀.isLt hm) hn⟩).val,
        MvPolynomial.C (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
          MvPolynomial.X (⟨⟨i₀.val, lt_of_lt_of_le i₀.isLt hm⟩, j⟩ :
            VarIdx (liftIdx w) n hn) =
    MvPolynomial.rename
        (varLift (liftIdx w) (hs := Nat.le_add_right _ _) (ht := hn) hm)
        (liftEv w (badRelPoly x ((liftE w) i₀).val)) := by
  have hi₀ : i₀.val < n := lt_of_lt_of_le i₀.isLt hm
  have hbad : badRelPoly x ((liftE w) i₀).val =
      MvPolynomial.C ((liftE w) i₀).val.elem -
        ∑ j : Fin ((liftE w) i₀).val.idx.val,
          MvPolynomial.C (algebraMap R B
              (x.get ⟨j.val, lt_trans j.isLt ((liftE w) i₀).val.idx.isLt⟩)) *
            MvPolynomial.X ⟨((liftE w) i₀).val, j⟩ := rfl
  rw [hbad, map_sub, map_sum, liftEv_C, map_sub, map_sum, MvPolynomial.rename_C]
  have hstepA_i₀ :
      liftStepA w ⟨i₀.val, Nat.lt_of_lt_of_le hi₀ hn⟩ =
        MvPolynomial.C ((liftE w) i₀).val.elem := by
    simp only [liftStepA, i₀.isLt, dite_true]
  rw [hstepA_i₀, MvPolynomial.rename_C]
  congr 1
  let iso : Fin ((liftE w) i₀).val.idx.val ≃
      Fin (liftIdx w ⟨i₀.val, Nat.lt_of_lt_of_le hi₀ hn⟩).val :=
    Fin.castOrderIso (congrArg Fin.val (liftIdx_lt w i₀).symm) |>.toEquiv
  refine (Fintype.sum_equiv iso _ _ fun j ↦ ?_).symm
  rw [map_mul, map_mul, liftEv_C, MvPolynomial.rename_C, liftEv_X w i₀ j, MvPolynomial.rename_X]
  rfl

private lemma liftRel_eval_hi (w : ModWitness R x (AllMod R x B))
    (k n : ℕ) (hk : k ≤ w.len) (hn : n ≤ liftM w + w.len) (hmk : liftM w + k ≤ n)
    (u : Fin k) :
    let hu : liftM w + u.val < n := by have := u.isLt; omega
    let s : Fin n := ⟨liftM w + u.val, hu⟩
    let u' : Fin w.len := ⟨u.val, lt_of_lt_of_le u.isLt hk⟩
    MvPolynomial.rename
        (varLift (liftIdx w) (hs := le_of_lt (lt_of_lt_of_le hu hn)) (ht := hn) (le_of_lt hu))
        (liftStepA w ⟨liftM w + u.val, lt_of_lt_of_le hu hn⟩) -
      ∑ j : Fin (liftIdx w ⟨liftM w + u.val, lt_of_lt_of_le hu hn⟩).val,
        MvPolynomial.C (σ := VarIdx (liftIdx w) n hn)
            (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
          MvPolynomial.X (R := B) (⟨s, j⟩ : VarIdx (liftIdx w) n hn) =
    liftPhi w k n hk hn hmk
      (MvPolynomial.rename
          (varLift w.idx (hs := le_of_lt u'.isLt) (ht := hk) (le_of_lt u.isLt))
          (liftPolyAllMod (w.stepA u')) -
        ∑ j : Fin (w.idx u').val,
          MvPolynomial.C (σ := VarIdx w.idx k hk)
              (MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (w.idx u').isLt⟩))) *
            MvPolynomial.X (⟨u, j⟩ : VarIdx w.idx k hk)) := by
  intro hu s u'
  have hstepA_u : liftStepA w ⟨liftM w + u.val, lt_of_lt_of_le hu hn⟩ =
      liftPhi w u.val (liftM w + u.val) (le_of_lt u'.isLt)
        (le_of_lt (lt_of_lt_of_le hu hn)) (le_refl _) (liftPolyAllMod (w.stepA u')) := by
    simp only [liftStepA, show ¬ liftM w + u.val < liftM w by omega, dite_false]
    have hval_eq : liftM w + u.val - liftM w = u.val := Nat.add_sub_cancel_left _ _
    have heq_step : ∀ (a : ℕ) (ha : a < w.len) (h1 : a ≤ w.len)
        (h2 : liftM w + a ≤ liftM w + u.val), a = u.val →
        liftPhi w a (liftM w + u.val) h1 (le_of_lt (lt_of_lt_of_le hu hn)) h2
          (liftPolyAllMod (w.stepA ⟨a, ha⟩)) =
        liftPhi w u.val (liftM w + u.val) (le_of_lt u'.isLt)
          (le_of_lt (lt_of_lt_of_le hu hn)) (le_refl _) (liftPolyAllMod (w.stepA u')) := by
      rintro _ ha h1 h2 rfl
      rfl
    exact heq_step _ _ _ (by omega) hval_eq
  rw [hstepA_u, ← liftPhi_rename w u.val k (liftM w + u.val) n (le_of_lt u'.isLt) hk
    (le_of_lt u.isLt) (le_of_lt (lt_of_lt_of_le hu hn)) hn (le_of_lt hu) (le_refl _) hmk,
    map_sub]
  congr 1
  rw [map_sum]
  have hidx_eq : liftIdx w ⟨liftM w + u.val, lt_of_lt_of_le hu hn⟩ = w.idx u' := by
    rw [liftIdx_ge w (lt_of_lt_of_le hu hn) (by omega)]
    congr 1
    ext
    dsimp only [u']
    omega
  let iso : Fin (liftIdx w ⟨liftM w + u.val, lt_of_lt_of_le hu hn⟩).val ≃
      Fin (w.idx u').val :=
    Fin.castOrderIso (congrArg Fin.val hidx_eq) |>.toEquiv
  refine Fintype.sum_equiv iso _ _ fun j ↦ ?_
  rw [map_mul, liftPhi_C_alg]
  simp only [liftPhi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  congr 1

private lemma liftStepEq (w : ModWitness R x (AllMod R x B)) (i : Fin (liftM w + w.len)) :
    MvPolynomial.C (algebraMap R B x[liftIdx w i]) * liftStepA w i -
      ∑ j : Fin (liftIdx w i).val,
        MvPolynomial.C (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w i).isLt⟩)) *
          liftStepR w i j =
    ∑ s : Fin i.val,
      liftStepH w i s *
        (MvPolynomial.rename
            (varLift (liftIdx w) (hs := le_of_lt (lt_trans s.isLt i.isLt))
              (ht := le_of_lt i.isLt) (le_of_lt s.isLt))
            (liftStepA w ⟨s.val, lt_trans s.isLt i.isLt⟩) -
          ∑ j : Fin (liftIdx w ⟨s.val, lt_trans s.isLt i.isLt⟩).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
              MvPolynomial.X ⟨s, j⟩) := by
  by_cases hi : i.val < liftM w
  · simp only [liftStepA, liftStepR, liftStepH, hi, dite_true]
    conv_rhs => rw [Finset.sum_eq_zero (fun _ _ ↦ zero_mul _)]
    have hidx_i : liftIdx w i = ((liftE w) ⟨i.val, hi⟩).val.idx := liftIdx_lt w ⟨i.val, hi⟩
    have hrel := congrArg (MvPolynomial.C (σ := VarIdx (liftIdx w) i.val (le_of_lt i.isLt)))
      (sub_eq_zero.mpr ((liftE w) ⟨i.val, hi⟩).val.rel)
    rw [map_sub, map_mul, map_sum, MvPolynomial.C_0] at hrel
    refine Eq.trans ?_ hrel
    refine congrArg₂ (· - ·) ?_ ?_
    · exact congrArg (fun k ↦ MvPolynomial.C (algebraMap R B x[k]) *
        MvPolynomial.C ((liftE w) ⟨i.val, hi⟩).val.elem) hidx_i
    · let iso : Fin (liftIdx w i).val ≃ Fin ((liftE w) ⟨i.val, hi⟩).val.idx.val :=
        Fin.castOrderIso (congrArg Fin.val hidx_i) |>.toEquiv
      refine Fintype.sum_equiv iso _ _ fun j ↦ ?_
      rw [map_mul]
      have hx_eq : x.get ⟨j.val, lt_trans j.isLt (liftIdx w i).isLt⟩ =
          x.get ⟨(iso j).val,
            lt_trans (iso j).isLt ((liftE w) ⟨i.val, hi⟩).val.idx.isLt⟩ := rfl
      have hj_eq : Fin.cast (congrArg Fin.val (liftIdx_lt w ⟨i.val, hi⟩)) j = iso j := by
        ext; simp [iso]
      rw [hx_eq, hj_eq]
  · let t : Fin w.len := ⟨i.val - liftM w, by omega⟩
    have hmi : liftM w + t.val = i.val := by dsimp only [t]; omega
    have hidx_i : liftIdx w i = w.idx t := by
      rw [show i = ⟨i.val, i.isLt⟩ from rfl, liftIdx_ge w i.isLt hi]
    have hlt_m : ∀ i₀ : Fin (liftM w), i₀.val < liftM w + w.len :=
      fun i₀ ↦ Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)
    have hi₀_lt : ∀ i₀ : Fin (liftM w), i₀.val < i.val := fun i₀ ↦ by
      have := i₀.isLt; omega
    have hu_lt : ∀ u : Fin t.val, liftM w + u.val < i.val := fun u ↦ by
      have := u.isLt; dsimp only [t] at *; omega
    have hΦ_diff :
        liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (le_of_eq hmi)
            (diffStep w t) =
          ∑ i₀ : Fin (liftM w),
            liftStepH w i ⟨i₀.val, hi₀_lt i₀⟩ *
              (MvPolynomial.rename
                  (varLift (liftIdx w) (hs := le_of_lt (hlt_m i₀)) (ht := le_of_lt i.isLt)
                    (le_of_lt (hi₀_lt i₀)))
                  (liftStepA w ⟨i₀.val, hlt_m i₀⟩) -
                ∑ j : Fin (liftIdx w ⟨i₀.val, hlt_m i₀⟩).val,
                  MvPolynomial.C
                      (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                    MvPolynomial.X ⟨⟨i₀.val, hi₀_lt i₀⟩, j⟩) := by
      classical
      have hsum_rel : diffStep w t = ∑ b ∈ liftS w,
          (∑ α ∈ (diffStep w t).support,
            if b ∈ liftFstep w t α then MvPolynomial.monomial α (liftCstep w t α b) else 0) *
            MvPolynomial.C (badRelPoly x b) :=
        eq_sum_mul_C_of_coeff_eq (liftS w) (diffStep w t) (liftFstep w t) (liftCstep w t)
          (badRelPoly x)
          (fun α hα b hb ↦ Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
              Finset.mem_biUnion.mpr ⟨α, hα, hb⟩⟩))
          (fun α _ ↦ liftStep_rep w t α)
      have hS_fin : (∑ b ∈ liftS w,
          (∑ α ∈ (diffStep w t).support,
            if b ∈ liftFstep w t α then MvPolynomial.monomial α (liftCstep w t α b) else 0) *
            MvPolynomial.C (badRelPoly x b)) =
          ∑ i₀ : Fin (liftM w),
            (∑ α ∈ (diffStep w t).support,
              if ((liftE w) i₀).val ∈ liftFstep w t α then
                MvPolynomial.monomial α (liftCstep w t α ((liftE w) i₀).val)
              else 0) *
              MvPolynomial.C (badRelPoly x ((liftE w) i₀).val) :=
        (Finset.sum_coe_sort (liftS w) _).symm.trans
          (Fintype.sum_equiv (liftE w) _ _ fun _ ↦ rfl).symm
      rw [hS_fin] at hsum_rel
      conv_lhs => rw [hsum_rel, map_sum]
      refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
      rw [map_mul]
      refine congrArg₂ (· * ·) ?_ ?_
      · simp only [liftStepH, hi, dite_false, i₀.isLt, dite_true]
        rfl
      · rw [liftRel_eval w i.val (le_of_lt i.isLt) (by omega) i₀]
        simp only [liftPhi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply]
        rfl
    have hΦ_lhs :
        liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (le_of_eq hmi)
            (diffStep w t) =
          (MvPolynomial.C (algebraMap R B x[liftIdx w i]) * liftStepA w i -
            ∑ j : Fin (liftIdx w i).val,
              MvPolynomial.C
                  (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w i).isLt⟩)) *
                liftStepR w i j) -
            ∑ u : Fin t.val,
              liftStepH w i ⟨liftM w + u.val, hu_lt u⟩ *
                (MvPolynomial.rename
                    (varLift (liftIdx w) (hs := le_of_lt (lt_trans (hu_lt u) i.isLt))
                      (ht := le_of_lt i.isLt) (le_of_lt (hu_lt u)))
                    (liftStepA w ⟨liftM w + u.val, lt_trans (hu_lt u) i.isLt⟩) -
                  ∑ j : Fin (liftIdx w ⟨liftM w + u.val, lt_trans (hu_lt u) i.isLt⟩).val,
                    MvPolynomial.C
                        (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                      MvPolynomial.X ⟨⟨liftM w + u.val, hu_lt u⟩, j⟩) := by
      rw [diffStep, map_sub, map_sub, map_mul, liftPhi_C_alg, map_sum, map_sum]
      refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_
      · refine congrArg₂ (· * ·) (congrArg (fun k ↦ MvPolynomial.C (algebraMap R B x[k]))
          hidx_i.symm) ?_
        simp only [liftStepA, hi, dite_false]
        rfl
      · let iso : Fin (w.idx t).val ≃ Fin (liftIdx w i).val :=
          Fin.castOrderIso (congrArg Fin.val hidx_i.symm) |>.toEquiv
        refine Fintype.sum_equiv iso _ _ fun j ↦ ?_
        rw [map_mul, liftPhi_C_alg]
        simp only [liftStepR, hi, dite_false]
        have hx_eq : x.get ⟨j.val, lt_trans j.isLt (w.idx t).isLt⟩ =
            x.get ⟨(iso j).val, lt_trans (iso j).isLt (liftIdx w i).isLt⟩ := rfl
        have hj_eq : Fin.cast (congrArg Fin.val hidx_i) (iso j) = j := by
          ext; simp [iso]
        rw [hx_eq, hj_eq]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_mul]
        have hH_eq :
            liftPhi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt) (le_of_eq hmi)
              (liftPolyAllMod (w.stepH t u)) =
            liftStepH w i ⟨liftM w + u.val, hu_lt u⟩ := by
          simp only [liftStepH, hi, dite_false,
            show ¬ liftM w + u.val < liftM w by omega, dite_false]
          have hu_eq :
              (⟨liftM w + u.val - liftM w, by dsimp only [t]; omega⟩ : Fin t.val) = u :=
            Fin.ext (Nat.add_sub_cancel_left _ _)
          rw [hu_eq]
        exact congrArg₂ (· * ·) hH_eq
          (liftRel_eval_hi w t.val i.val (le_of_lt t.isLt) (le_of_lt i.isLt)
            (le_of_eq hmi) u).symm
    have hsplit : (∑ s : Fin i.val,
        liftStepH w i s *
          (MvPolynomial.rename
              (varLift (liftIdx w) (hs := le_of_lt (lt_trans s.isLt i.isLt))
                (ht := le_of_lt i.isLt) (le_of_lt s.isLt))
              (liftStepA w ⟨s.val, lt_trans s.isLt i.isLt⟩) -
            ∑ j : Fin (liftIdx w ⟨s.val, lt_trans s.isLt i.isLt⟩).val,
              MvPolynomial.C
                  (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                MvPolynomial.X ⟨s, j⟩)) =
        (∑ i₀ : Fin (liftM w),
          liftStepH w i ⟨i₀.val, hi₀_lt i₀⟩ *
            (MvPolynomial.rename
                (varLift (liftIdx w) (hs := le_of_lt (hlt_m i₀)) (ht := le_of_lt i.isLt)
                  (le_of_lt (hi₀_lt i₀)))
                (liftStepA w ⟨i₀.val, hlt_m i₀⟩) -
              ∑ j : Fin (liftIdx w ⟨i₀.val, hlt_m i₀⟩).val,
                MvPolynomial.C
                    (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                  MvPolynomial.X ⟨⟨i₀.val, hi₀_lt i₀⟩, j⟩)) +
        (∑ u : Fin t.val,
          liftStepH w i ⟨liftM w + u.val, hu_lt u⟩ *
            (MvPolynomial.rename
                (varLift (liftIdx w) (hs := le_of_lt (lt_trans (hu_lt u) i.isLt))
                  (ht := le_of_lt i.isLt) (le_of_lt (hu_lt u)))
                (liftStepA w ⟨liftM w + u.val, lt_trans (hu_lt u) i.isLt⟩) -
              ∑ j : Fin (liftIdx w ⟨liftM w + u.val, lt_trans (hu_lt u) i.isLt⟩).val,
                MvPolynomial.C
                    (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                  MvPolynomial.X ⟨⟨liftM w + u.val, hu_lt u⟩, j⟩)) := by
      let iso : Fin (liftM w + t.val) ≃ Fin i.val := Fin.castOrderIso hmi |>.toEquiv
      refine (Fintype.sum_equiv iso _ _ (fun _ ↦ rfl)).symm.trans ?_
      rw [Fin.sum_univ_add]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ rfl)
        (Finset.sum_congr rfl fun _ _ ↦ rfl)
    have hsub := sub_eq_iff_eq_add.mp hΦ_lhs.symm
    exact (hsub.trans (congrArg (· + _) hΦ_diff)).trans hsplit.symm

private lemma liftSolEq (w : ModWitness R x (AllMod R x B)) :
    (1 : MvPolynomial (VarIdx (liftIdx w) (liftM w + w.len) (le_refl _)) B) -
      ∑ k : Fin x.length, MvPolynomial.C (algebraMap R B x[k]) * liftSolQ w k =
    ∑ s : Fin (liftM w + w.len),
      liftSolK w s *
        (MvPolynomial.rename
            (varLift (liftIdx w) (hs := le_of_lt s.isLt) (ht := le_refl _) (le_of_lt s.isLt))
            (liftStepA w s) -
          ∑ j : Fin (liftIdx w s).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w s).isLt⟩)) *
              MvPolynomial.X ⟨s, j⟩) := by
  classical
  have hsolK_lt : ∀ i₀ : Fin (liftM w),
      liftSolK w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩ =
        liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _)
          (∑ α ∈ (diffSol w).support,
            if ((liftE w) i₀).val ∈ liftFsol w α then
              MvPolynomial.monomial α (liftCsol w α ((liftE w) i₀).val)
            else 0) := fun i₀ ↦ by
    simp only [liftSolK, i₀.isLt, dite_true]
  have hsolK_ge : ∀ t : Fin w.len,
      liftSolK w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩ =
        liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _)
          (liftPolyAllMod (w.solK t)) := fun t ↦ by
    simp only [liftSolK, show ¬ liftM w + t.val < liftM w by omega, dite_false]
    have ht_eq :
        (⟨liftM w + t.val - liftM w, by have := t.isLt; omega⟩ : Fin w.len) = t :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [ht_eq]
  have hΦ_diff :
      liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _) (diffSol w) =
        ∑ i₀ : Fin (liftM w),
          liftSolK w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩ *
            (MvPolynomial.rename
                (varLift (liftIdx w)
                  (hs := le_of_lt (Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)))
                  (ht := le_refl (liftM w + w.len))
                  (le_of_lt (Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _))))
                (liftStepA w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩) -
              ∑ j : Fin (liftIdx w ⟨i₀.val,
                  Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩).val,
                MvPolynomial.C
                    (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                  MvPolynomial.X ⟨⟨i₀.val,
                    Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩, j⟩) := by
    classical
    have hsum_rel : diffSol w = ∑ b ∈ liftS w,
        (∑ α ∈ (diffSol w).support,
          if b ∈ liftFsol w α then MvPolynomial.monomial α (liftCsol w α b) else 0) *
          MvPolynomial.C (badRelPoly x b) :=
      eq_sum_mul_C_of_coeff_eq (liftS w) (diffSol w) (liftFsol w) (liftCsol w) (badRelPoly x)
        (fun α hα b hb ↦ Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨α, hα, hb⟩))
        (fun α _ ↦ liftSol_rep w α)
    have hS_fin : (∑ b ∈ liftS w,
        (∑ α ∈ (diffSol w).support,
          if b ∈ liftFsol w α then MvPolynomial.monomial α (liftCsol w α b) else 0) *
          MvPolynomial.C (badRelPoly x b)) =
        ∑ i₀ : Fin (liftM w),
          (∑ α ∈ (diffSol w).support,
            if ((liftE w) i₀).val ∈ liftFsol w α then
              MvPolynomial.monomial α (liftCsol w α ((liftE w) i₀).val)
            else 0) *
            MvPolynomial.C (badRelPoly x ((liftE w) i₀).val) :=
      (Finset.sum_coe_sort (liftS w) _).symm.trans
        (Fintype.sum_equiv (liftE w) _ _ fun _ ↦ rfl).symm
    rw [hS_fin] at hsum_rel
    conv_lhs => rw [hsum_rel, map_sum]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    rw [map_mul]
    refine congrArg₂ (· * ·) (hsolK_lt i₀).symm ?_
    rw [liftRel_eval w (liftM w + w.len) (le_refl _) (Nat.le_add_right _ _) i₀]
    simp only [liftPhi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply]
    rfl
  have hΦ_lhs :
      liftPhi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _) (diffSol w) =
        ((1 : MvPolynomial (VarIdx (liftIdx w) (liftM w + w.len) (le_refl _)) B) -
          ∑ k : Fin x.length, MvPolynomial.C (algebraMap R B x[k]) * liftSolQ w k) -
          ∑ t : Fin w.len,
            liftSolK w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩ *
              (MvPolynomial.rename
                  (varLift (liftIdx w)
                    (hs := le_of_lt (Nat.add_lt_add_left t.isLt (liftM w)))
                    (ht := le_refl (liftM w + w.len))
                    (le_of_lt (Nat.add_lt_add_left t.isLt (liftM w))))
                  (liftStepA w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩) -
                ∑ j : Fin (liftIdx w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩).val,
                  MvPolynomial.C
                      (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
                    MvPolynomial.X ⟨⟨liftM w + t.val,
                      Nat.add_lt_add_left t.isLt _⟩, j⟩) := by
    rw [diffSol, map_sub, map_sub, map_one, map_sum, map_sum]
    refine congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_))
      (Finset.sum_congr rfl fun t _ ↦ ?_)
    · rw [map_mul, liftPhi_C_alg]
      rfl
    · rw [map_mul, hsolK_ge t,
        liftRel_eval_hi w w.len (liftM w + w.len) (le_refl w.len) (le_refl _) (le_refl _) t]
  rw [Fin.sum_univ_add]
  have hsplit_lo : ∀ i₀ : Fin (liftM w),
      liftSolK w (Fin.castAdd w.len i₀) *
        (MvPolynomial.rename
            (varLift (liftIdx w) (hs := le_of_lt (Fin.castAdd w.len i₀).isLt)
              (ht := le_refl (liftM w + w.len)) (le_of_lt (Fin.castAdd w.len i₀).isLt))
            (liftStepA w ⟨(Fin.castAdd w.len i₀).val, (Fin.castAdd w.len i₀).isLt⟩) -
          ∑ j : Fin (liftIdx w ⟨(Fin.castAdd w.len i₀).val,
              (Fin.castAdd w.len i₀).isLt⟩).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
              MvPolynomial.X ⟨Fin.castAdd w.len i₀, j⟩) =
      liftSolK w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩ *
        (MvPolynomial.rename
            (varLift (liftIdx w)
              (hs := le_of_lt (Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)))
              (ht := le_refl (liftM w + w.len))
              (le_of_lt (Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _))))
            (liftStepA w ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩) -
          ∑ j : Fin (liftIdx w ⟨i₀.val,
              Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
              MvPolynomial.X
                ⟨⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt (Nat.le_add_right _ _)⟩, j⟩) :=
    fun _ ↦ rfl
  have hsplit_hi : ∀ t : Fin w.len,
      liftSolK w (Fin.natAdd (liftM w) t) *
        (MvPolynomial.rename
            (varLift (liftIdx w) (hs := le_of_lt (Fin.natAdd (liftM w) t).isLt)
              (ht := le_refl (liftM w + w.len)) (le_of_lt (Fin.natAdd (liftM w) t).isLt))
            (liftStepA w ⟨(Fin.natAdd (liftM w) t).val, (Fin.natAdd (liftM w) t).isLt⟩) -
          ∑ j : Fin (liftIdx w ⟨(Fin.natAdd (liftM w) t).val,
              (Fin.natAdd (liftM w) t).isLt⟩).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
              MvPolynomial.X ⟨Fin.natAdd (liftM w) t, j⟩) =
      liftSolK w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩ *
        (MvPolynomial.rename
            (varLift (liftIdx w) (hs := le_of_lt (Nat.add_lt_add_left t.isLt (liftM w)))
              (ht := le_refl (liftM w + w.len))
              (le_of_lt (Nat.add_lt_add_left t.isLt (liftM w))))
            (liftStepA w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩) -
          ∑ j : Fin (liftIdx w ⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩).val,
            MvPolynomial.C
                (algebraMap R B (x.get ⟨j.val, lt_trans j.isLt (liftIdx w _).isLt⟩)) *
              MvPolynomial.X ⟨⟨liftM w + t.val, Nat.add_lt_add_left t.isLt _⟩, j⟩) :=
    fun _ ↦ rfl
  rw [Finset.sum_congr rfl (fun i₀ _ ↦ hsplit_lo i₀),
    Finset.sum_congr rfl (fun t _ ↦ hsplit_hi t), ← hΦ_diff]
  exact sub_eq_iff_eq_add.mp hΦ_lhs.symm

end LiftHelpers

private noncomputable def modWitnessLiftAllMod {R : Type u} [CommRing R] {x : List R}
    {B : Type u} [CommRing B] [Algebra R B]
    (w : ModWitness R x (AllMod R x B)) : ModWitness R x B where
  len := liftM w + w.len
  idx := liftIdx w
  stepA := liftStepA w
  stepR := liftStepR w
  stepH := liftStepH w
  stepEq := liftStepEq w
  solQ := liftSolQ w
  solK := liftSolK w
  solEq := liftSolEq w

private lemma exists_modWitness_lift_iterMod {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] :
    ∀ (n : ℕ), ModWitness R x (IterModRing R x B₀ n) → Nonempty (ModWitness R x B₀)
  | 0, w => ⟨w⟩
  | n + 1, w => exists_modWitness_lift_iterMod n (modWitnessLiftAllMod w)

/-- If `1 ∈ Ideal.ofList x • ⊤` inside `ColimMod R x B₀`, then there exists a finite
`ModWitness` over `B₀`. -/
theorem exists_modWitness_of_one_mem_colimMod {R : Type u} [CommRing R] {x : List R}
    {B₀ : Type u} [CommRing B₀] [Algebra R B₀] :
    let _ := colimModAlgebra R x B₀
    (1 : ColimMod R x B₀) ∈ (Ideal.ofList x • (⊤ : Submodule R (ColimMod R x B₀))) →
      Nonempty (ModWitness R x B₀) := by
  intro _ hmem
  rw [mem_ofList_smul_top_iff] at hmem
  obtain ⟨r, hr⟩ := hmem
  obtain ⟨N, rN, hrN⟩ := colimMod_exists_common_stage (B₀ := B₀) r
  let ofC (n : ℕ) := Ring.DirectLimit.of (IterModRing R x B₀)
    (fun _ _ h ↦ (iterModTrans R x B₀ h).toRingHom) n
  have hzero : ofC N ((1 : IterModRing R x B₀ N) -
      ∑ k : Fin x.length, algebraMap R (IterModRing R x B₀ N) x[k] * rN k) = 0 := by
    rw [map_sub, map_one, map_sum]
    have hsum : (∑ k : Fin x.length,
        ofC N (algebraMap R (IterModRing R x B₀ N) x[k] * rN k)) = 1 := by
      rw [hr]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, colimMod_of_algebraMap, hrN k]
    rw [hsum, sub_self]
  obtain ⟨n, hNn, hn⟩ := Ring.DirectLimit.of.zero_exact hzero
  have hn1 : (1 : IterModRing R x B₀ n) =
      ∑ k : Fin x.length, algebraMap R (IterModRing R x B₀ n) x[k] *
        iterModTrans R x B₀ hNn (rN k) := by
    apply sub_eq_zero.mp
    have hmap : iterModTrans R x B₀ hNn ((1 : IterModRing R x B₀ N) -
        ∑ k : Fin x.length, algebraMap R (IterModRing R x B₀ N) x[k] * rN k) = 0 := hn
    rw [map_sub, map_one, map_sum] at hmap
    have hsum : (∑ k : Fin x.length,
        iterModTrans R x B₀ hNn (algebraMap R (IterModRing R x B₀ N) x[k] * rN k)) =
        ∑ k : Fin x.length, algebraMap R (IterModRing R x B₀ n) x[k] *
          iterModTrans R x B₀ hNn (rN k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, (iterModTrans R x B₀ hNn).commutes]
    rwa [hsum] at hmap
  refine exists_modWitness_lift_iterMod n
    { len := 0
      idx := Fin.elim0
      stepA := fun t ↦ Fin.elim0 t
      stepR := fun t ↦ Fin.elim0 t
      stepH := fun t ↦ Fin.elim0 t
      stepEq := fun t ↦ Fin.elim0 t
      solQ := fun k ↦ MvPolynomial.C (iterModTrans R x B₀ hNn (rN k))
      solK := fun t ↦ Fin.elim0 t
      solEq := by
        simp only [Fin.sum_univ_zero, sub_eq_zero]
        rw [← map_one MvPolynomial.C, hn1, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul] }

end WitnessExtraction

end AlgebraModification

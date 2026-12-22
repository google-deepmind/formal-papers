module

public import PaperLib.Algebra.WeightedGraphAlgebra.NormalForm.Defs
public import Mathlib.Algebra.Module.End
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Hazrat–Preusser Normal-Form Basis Theorem for Weighted Leavitt Path Algebras

Constructs the faithful left-regular representation of `Quiver.WeightedLeavittPathAlgebra k V w`
on the free `k`-module `NodPath V w spec →₀ k` over an arbitrary commutative ring `k` and
arbitrary quiver `V`, and deduces the Hazrat–Preusser normal-form basis theorem in Lean with
standard axioms.

## Main declarations
* `Quiver.WeightedLeavittPathAlgebra.leftRegularRep`: faithful left-regular representation
  `WeightedLeavittPathAlgebra k V w →ₙₐ[k] Module.End k (NodPath V w spec →₀ k)`.
* `Quiver.WeightedLeavittPathAlgebra.leftRegularRep_eval_single_vertex`:
  `leftRegularRep (p.val.eval k)` maps `Finsupp.single (NodPath.vertex p.val.tgt) 1` to
  `Finsupp.single p 1`.
* `Quiver.linearIndependent_eval_nodPath`, `Quiver.span_eval_nodPath_eq_top`.
* `Quiver.WeightedLeavittPathAlgebra.nodPathBasis`,
  `Quiver.WeightedLeavittPathAlgebra.nodPathBasis_apply`,
  `Quiver.WeightedLeavittPathAlgebra.nodPathBasis_repr_mul`.
* `Quiver.WeightedLeavittPathAlgebra.vertex_ne_zero`,
  `Quiver.WeightedLeavittPathAlgebra.instNontrivial`, `Quiver.NodPath.eval_ne_zero`.
-/

public section

universe u v w

namespace Quiver

section LeftRegularRep

variable {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V] {w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+}

private theorem end_ext {spec : ∀ u : V, IsRegularVertex u → Star u}
    {T₁ T₂ : Module.End k (NodPath V w spec →₀ k)}
    (h : ∀ p : NodPath V w spec, T₁ (Finsupp.single p 1) = T₂ (Finsupp.single p 1)) :
    T₁ = T₂ := by
  apply LinearMap.ext
  intro m
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m₁ m₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single p c =>
    have hc : Finsupp.single p c = c • Finsupp.single p (1 : k) := by simp
    rw [hc, map_smul, map_smul, h p]

private noncomputable def starFinset {u : V} (hu : IsRegularVertex u) : Finset (Star u) :=
  (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset

private theorem mem_starFinset {u : V} (hu : IsRegularVertex u) (x : Star u) :
    x ∈ starFinset hu := by simp [starFinset]

private noncomputable def actVertexSingle {spec : ∀ u : V, IsRegularVertex u → Star u}
    (u : V) (p : NodPath V w spec) : NodPath V w spec →₀ k :=
  @ite _ (u = p.val.src) (Classical.propDecidable _) (Finsupp.single p 1) 0

private noncomputable def actVertexLin {spec : ∀ u : V, IsRegularVertex u → Star u} (u : V) :
    Module.End k (NodPath V w spec →₀ k) :=
  Finsupp.linearCombination k (actVertexSingle (k := k) (spec := spec) u)

private theorem actVertexLin_single {spec : ∀ u : V, IsRegularVertex u → Star u}
    (u : V) (p : NodPath V w spec) :
    actVertexLin (k := k) (spec := spec) u (Finsupp.single p 1) =
      @ite _ (u = p.val.src) (Classical.propDecidable _) (Finsupp.single p 1) 0 := by
  simp [actVertexLin, actVertexSingle]

private noncomputable def prependProtectedSingle {spec : ∀ u : V, IsRegularVertex u → Star u}
    (l : DLetter V w) (hl : IsRightProtected spec l) (p : NodPath V w spec) :
    NodPath V w spec →₀ k :=
  @dite _ (l.tgt = p.val.src) (Classical.propDecidable _)
    (fun h ↦ Finsupp.single (NodPath.consOfRightProtected l hl p h) 1) (fun _ ↦ 0)

private noncomputable def prependProtectedLin {spec : ∀ u : V, IsRegularVertex u → Star u}
    (l : DLetter V w) (hl : IsRightProtected spec l) :
    Module.End k (NodPath V w spec →₀ k) :=
  Finsupp.linearCombination k (prependProtectedSingle (k := k) l hl)

private theorem prependProtectedLin_single {spec : ∀ u : V, IsRegularVertex u → Star u}
    (l : DLetter V w) (hl : IsRightProtected spec l) (p : NodPath V w spec) :
    prependProtectedLin (k := k) l hl (Finsupp.single p 1) =
      prependProtectedSingle l hl p := by simp [prependProtectedLin]

private theorem isRegularVertex_of_forb_arrow_ghost {spec : ∀ u : V, IsRegularVertex u → Star u}
    {a₁ b₁ a₂ b₂ : V} {e : a₁ ⟶ b₁} {i : Fin (w e : ℕ)} {f : a₂ ⟶ b₂} {j : Fin (w f : ℕ)}
    (h : IsForbiddenPair spec (DLetter.arrow e i) (DLetter.ghost f j)) :
    IsRegularVertex a₁ := by
  rcases (isForbiddenPair_iff spec _ _).mp h with ⟨u, hu, _, _, h₁, _⟩ | hbad
  · cases h₁; exact hu
  · rcases hbad with ⟨_, _, _, _, _, _, _, _, hbad, _⟩; cases hbad

private noncomputable def actLetterSingle {spec : ∀ u : V, IsRegularVertex u → Star u}
    (l : DLetter V w) (p : NodPath V w spec) : NodPath V w spec →₀ k :=
  @dite _ (l.tgt = p.val.src) (Classical.propDecidable _)
    (fun hmatch ↦
      @dite _ (p.val.letters = []) (Classical.propDecidable _)
        (fun hnil ↦ Finsupp.single (NodPath.cons l p hmatch (fun hne ↦ absurd hnil hne)) 1)
        (fun hne ↦
          let l' := p.val.letters.head hne
          let q := p.tail hne
          @dite _ (IsForbiddenPair spec l l') (Classical.propDecidable _)
            (fun hforb ↦
              match l, l', hforb with
              | .arrow (a := a₁) (b := _) e i, .ghost (a := _) (b := _) f j, hforb =>
                let hu : IsRegularVertex a₁ := isRegularVertex_of_forb_arrow_ghost hforb
                (@ite _ (i.val = j.val) (Classical.propDecidable _) (Finsupp.single q 1) 0) -
                  ∑ x ∈ starFinset hu,
                    @dite _ (x = spec a₁ hu) (Classical.propDecidable _)
                      (fun _ ↦ 0)
                      (fun hxne ↦
                        if hi : i.val < (w x.2 : ℕ) then
                          if hj : j.val < (w x.2 : ℕ) then
                            prependProtectedLin (k := k) (.arrow x.2 ⟨i.val, hi⟩)
                              (isRightProtected_arrow_of_ne_spec spec x.2 ⟨i.val, hi⟩
                                fun _ ↦ hxne)
                              (actLetterSingle (.ghost x.2 ⟨j.val, hj⟩) q)
                          else 0
                        else 0)
              | .ghost (a := _) (b := _) e _, .arrow (a := _) (b := _) f _, _ =>
                (@ite _ (DLetter.arrow e ⟨0, (w e).pos⟩ = DLetter.arrow f ⟨0, (w f).pos⟩)
                    (Classical.propDecidable _) (Finsupp.single q 1) 0) -
                  ∑ r : Fin (min (w e : ℕ) (w f : ℕ)),
                    if hr : 1 ≤ r.val then
                      prependProtectedLin (k := k)
                        (.ghost e ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left _ _)⟩)
                        (isRightProtected_ghost_of_pos spec e hr)
                        (actLetterSingle
                          (.arrow f ⟨r.val, lt_of_lt_of_le r.isLt (min_le_right _ _)⟩) q)
                    else 0
              | .arrow _ _, .arrow _ _, hforb =>
                False.elim (not_isForbiddenPair_arrow_arrow spec _ _ _ _ hforb)
              | .ghost _ _, .ghost _ _, hforb =>
                False.elim (not_isForbiddenPair_ghost_ghost spec _ _ _ _ hforb))
            (fun hnotforb ↦
              Finsupp.single (NodPath.cons l p hmatch (fun _ ↦ hnotforb)) 1)))
    (fun _ ↦ 0)
termination_by p.val.length
decreasing_by
  · have hpos : 0 < p.val.length := List.length_pos_iff.mpr hne
    simp only [NodPath.tail_val, DPath.tail_length]
    omega
  · have hpos : 0 < p.val.length := List.length_pos_iff.mpr hne
    simp only [NodPath.tail_val, DPath.tail_length]
    omega

private noncomputable def actLetterLin {spec : ∀ u : V, IsRegularVertex u → Star u}
    (l : DLetter V w) : Module.End k (NodPath V w spec →₀ k) :=
  Finsupp.linearCombination k (actLetterSingle (k := k) (spec := spec) l)

private theorem actLetterLin_single {spec : ∀ u : V, IsRegularVertex u → Star u}
    (l : DLetter V w) (p : NodPath V w spec) :
    actLetterLin (k := k) (spec := spec) l (Finsupp.single p 1) = actLetterSingle l p := by
  simp [actLetterLin]

private theorem actLetterSingle_of_ne {spec : ∀ u : V, IsRegularVertex u → Star u}
    {l : DLetter V w} {p : NodPath V w spec} (h : l.tgt ≠ p.val.src) :
    actLetterSingle (k := k) l p = 0 := by
  rw [actLetterSingle]; simp [h]

private theorem actLetterSingle_of_not_forb {spec : ∀ u : V, IsRegularVertex u → Star u}
    {l : DLetter V w} {p : NodPath V w spec} (hmatch : l.tgt = p.val.src)
    (hforb : ∀ hne : p.val.letters ≠ [], ¬ IsForbiddenPair spec l (p.val.letters.head hne)) :
    actLetterSingle (k := k) l p = Finsupp.single (NodPath.cons l p hmatch hforb) 1 := by
  rw [actLetterSingle]
  by_cases hnil : p.val.letters = []
  · simp [hmatch, hnil]
  · simp [hmatch, hnil, hforb hnil]

private theorem actLetterLin_eq_prependProtectedLin {spec : ∀ u : V, IsRegularVertex u → Star u}
    (l : DLetter V w) (hl : IsRightProtected spec l) :
    actLetterLin (k := k) (spec := spec) l = prependProtectedLin l hl := by
  apply end_ext
  intro p
  rw [actLetterLin_single, prependProtectedLin_single, prependProtectedSingle]
  by_cases hmatch : l.tgt = p.val.src
  · simp only [hmatch, ↓reduceDIte]
    exact actLetterSingle_of_not_forb hmatch (fun _ ↦ (isRightProtected_iff spec l).mp hl _)
  · simp [hmatch, actLetterSingle_of_ne hmatch]

private theorem actLetterSingle_cons_spec_arrow_ghost {spec : ∀ u : V, IsRegularVertex u → Star u}
    {u : V} (hu : IsRegularVertex u) (i j : Fin (w (spec u hu).2 : ℕ))
    (q : NodPath V w spec) (hq : (DLetter.ghost (w := w) (spec u hu).2 j).tgt = q.val.src)
    (hforb : ∀ hne : q.val.letters ≠ [],
      ¬ IsForbiddenPair spec (.ghost (spec u hu).2 j) (q.val.letters.head hne)) :
    actLetterSingle (k := k) (.arrow (spec u hu).2 i)
        (NodPath.cons (.ghost (spec u hu).2 j) q hq hforb) =
      (@ite _ (i = j) (Classical.propDecidable _) (Finsupp.single q 1) 0) -
        ∑ x ∈ starFinset hu,
          @dite _ (x = spec u hu) (Classical.propDecidable _)
            (fun _ ↦ 0)
            (fun _ ↦
              if hi : i.val < (w x.2 : ℕ) then
                if hj : j.val < (w x.2 : ℕ) then
                  actLetterLin (k := k) (.arrow x.2 ⟨i.val, hi⟩)
                    (actLetterLin (k := k) (.ghost x.2 ⟨j.val, hj⟩) (Finsupp.single q 1))
                else 0
              else 0) := by
  have hmatch : (DLetter.arrow (w := w) (spec u hu).2 i).tgt =
      (NodPath.cons (.ghost (spec u hu).2 j) q hq hforb).val.src := rfl
  have hne : (NodPath.cons (.ghost (spec u hu).2 j) q hq hforb).val.letters ≠ [] :=
    List.cons_ne_nil _ _
  have htail : (NodPath.cons (.ghost (spec u hu).2 j) q hq hforb).tail hne = q :=
    Subtype.ext (DPath.ext_of_src_letters hq rfl)
  have hf : IsForbiddenPair spec (.arrow (spec u hu).2 i)
      ((NodPath.cons (.ghost (spec u hu).2 j) q hq hforb).val.letters.head hne) :=
    (isForbiddenPair_arrow_ghost_iff spec _ _ _ _).mpr ⟨hu, rfl, rfl⟩
  rw [actLetterSingle]
  simp only [hmatch, hne, hf, ↓reduceDIte]
  rw [htail]
  dsimp only [NodPath.cons_val, DPath.cons_letters, List.head]
  congr 1
  · by_cases hij : i = j
    · subst hij; simp
    · have hij' : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      simp only [hij, hij', ↓reduceIte]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x = spec u hu
    · simp [hx]
    · simp only [hx, ↓reduceDIte]
      split_ifs with hi hj
      · rw [← actLetterLin_eq_prependProtectedLin, actLetterLin_single]
      · rfl
      · rfl

private theorem actLetterSingle_cons_ghost_arrow_zero {spec : ∀ u : V, IsRegularVertex u → Star u}
    {u : V} (x y : Star u) (q : NodPath V w spec)
    (hq : (DLetter.arrow (w := w) y.2 ⟨0, (w y.2).pos⟩).tgt = q.val.src)
    (hforb : ∀ hne : q.val.letters ≠ [],
      ¬ IsForbiddenPair spec (.arrow y.2 ⟨0, (w y.2).pos⟩) (q.val.letters.head hne)) :
    actLetterSingle (k := k) (.ghost x.2 ⟨0, (w x.2).pos⟩)
        (NodPath.cons (.arrow y.2 ⟨0, (w y.2).pos⟩) q hq hforb) =
      (@ite _ (x = y) (Classical.propDecidable _) (Finsupp.single q 1) 0) -
        ∑ r : Fin (min (w x.2 : ℕ) (w y.2 : ℕ)),
          if 1 ≤ r.val then
            actLetterLin (k := k)
              (.ghost x.2 ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left _ _)⟩)
              (actLetterLin (k := k)
                (.arrow y.2 ⟨r.val, lt_of_lt_of_le r.isLt (min_le_right _ _)⟩)
                (Finsupp.single q 1))
          else 0 := by
  have hmatch : (DLetter.ghost (w := w) x.2 ⟨0, (w x.2).pos⟩).tgt =
      (NodPath.cons (.arrow y.2 ⟨0, (w y.2).pos⟩) q hq hforb).val.src := rfl
  have hne : (NodPath.cons (.arrow y.2 ⟨0, (w y.2).pos⟩) q hq hforb).val.letters ≠ [] :=
    List.cons_ne_nil _ _
  have htail : (NodPath.cons (.arrow y.2 ⟨0, (w y.2).pos⟩) q hq hforb).tail hne = q :=
    Subtype.ext (DPath.ext_of_src_letters hq rfl)
  have hf : IsForbiddenPair spec (.ghost x.2 ⟨0, (w x.2).pos⟩)
      ((NodPath.cons (.arrow y.2 ⟨0, (w y.2).pos⟩) q hq hforb).val.letters.head hne) :=
    (isForbiddenPair_ghost_arrow_iff spec _ _ _ _).mpr ⟨rfl, rfl⟩
  rw [actLetterSingle]
  simp only [hmatch, hne, hf, ↓reduceDIte]
  rw [htail]
  dsimp only [NodPath.cons_val, DPath.cons_letters, List.head]
  have hxy : (DLetter.arrow (w := w) x.2 ⟨0, (w x.2).pos⟩ =
      DLetter.arrow (w := w) y.2 ⟨0, (w y.2).pos⟩) ↔ x = y := by
    rcases x with ⟨b₁, e₁⟩; rcases y with ⟨b₂, e₂⟩
    exact ⟨fun h ↦ by cases h; rfl, fun h ↦ by cases h; rfl⟩
  congr 1
  · by_cases hxy' : x = y
    · simp only [hxy.mpr hxy', hxy', ↓reduceIte]
    · simp only [mt hxy.mp hxy', hxy', ↓reduceIte]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · rw [← actLetterLin_eq_prependProtectedLin, actLetterLin_single]
    · rfl

/-! #### Support-source invariant and relations (i)–(ii) -/

private theorem prependProtectedLin_mem_support_src {spec : ∀ u : V, IsRegularVertex u → Star u}
    (l : DLetter V w) (hl : IsRightProtected spec l) (m : NodPath V w spec →₀ k) :
    actVertexLin (k := k) (spec := spec) l.src (prependProtectedLin l hl m) =
      prependProtectedLin l hl m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m₁ m₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single p c =>
    have hc : Finsupp.single p c = c • Finsupp.single p (1 : k) := by simp
    rw [hc, map_smul, map_smul, prependProtectedLin_single, prependProtectedSingle]
    split_ifs with h
    · rw [actVertexLin_single]; simp
    · simp

private theorem actVertexLin_comp_actLetterLin {spec : ∀ u : V, IsRegularVertex u → Star u}
    (l : DLetter V w) :
    actVertexLin (k := k) (spec := spec) l.src * actLetterLin l = actLetterLin l := by
  apply end_ext
  intro p
  change actVertexLin l.src (actLetterLin l (Finsupp.single p 1)) =
    actLetterLin l (Finsupp.single p 1)
  rw [actLetterLin_single, actLetterSingle]
  by_cases hmatch : l.tgt = p.val.src
  · simp only [hmatch, ↓reduceDIte]
    by_cases hnil : p.val.letters = []
    · simp only [hnil, ↓reduceDIte, actVertexLin_single]; simp
    · simp only [hnil, ↓reduceDIte]
      by_cases hforb : IsForbiddenPair spec l (p.val.letters.head hnil)
      · simp only [hforb, ↓reduceDIte]
        let q := p.tail hnil
        have hqsrc : q.val.src = (p.val.letters.head hnil).tgt := rfl
        change actVertexLin l.src _ = _
        generalize hl' : p.val.letters.head hnil = l' at hforb hqsrc ⊢
        cases l with
        | arrow e i =>
          cases l' with
          | arrow _ _ => exact False.elim (not_isForbiddenPair_arrow_arrow spec _ _ _ _ hforb)
          | ghost f j =>
            dsimp only [DLetter.src_arrow]
            rcases (isForbiddenPair_iff spec _ _).mp hforb with ⟨u, hu, i', j', h₁, h₂⟩ | hbad
            · cases h₁; cases h₂
              rw [map_sub, map_sum]
              congr 1
              · split_ifs
                · rw [actVertexLin_single]
                  exact ite_eq_left hqsrc.symm
                · simp
              · refine Finset.sum_congr rfl fun x _ ↦ ?_
                split_ifs with hx hi hj
                all_goals try exact map_zero _
                exact prependProtectedLin_mem_support_src (.arrow x.2 ⟨i'.val, hi⟩) _ _
            · rcases hbad with ⟨_, _, _, _, _, _, _, _, hbad, _⟩; cases hbad
        | ghost e i =>
          cases l' with
          | ghost _ _ => exact False.elim (not_isForbiddenPair_ghost_ghost spec _ _ _ _ hforb)
          | arrow f j =>
            dsimp only [DLetter.src_ghost]
            rw [map_sub, map_sum]
            congr 1
            · split_ifs with hef
              · cases hef
                rw [actVertexLin_single]
                exact ite_eq_left hqsrc.symm
              · simp
            · refine Finset.sum_congr rfl fun r _ ↦ ?_
              split_ifs with hr
              · exact prependProtectedLin_mem_support_src (.ghost e _) _ _
              · exact map_zero _
      · simp only [hforb, ↓reduceDIte, actVertexLin_single]; simp
  · simp [hmatch]

private theorem actLetterLin_comp_actVertexLin {spec : ∀ u : V, IsRegularVertex u → Star u}
    (l : DLetter V w) :
    actLetterLin (k := k) (spec := spec) l * actVertexLin l.tgt = actLetterLin l := by
  apply end_ext
  intro p
  change actLetterLin l (actVertexLin l.tgt (Finsupp.single p 1)) =
    actLetterLin l (Finsupp.single p 1)
  rw [actVertexLin_single]
  split_ifs with h
  · rfl
  · rw [map_zero, actLetterLin_single, actLetterSingle_of_ne h]

/-! #### Relation (iii) verification -/

private theorem isForbiddenPair_arrow_change_idx {spec : ∀ u : V, IsRegularVertex u → Star u}
    {a b : V} {e : a ⟶ b} {i₁ i₂ : Fin (w e : ℕ)} {l' : DLetter V w}
    (h : IsForbiddenPair spec (DLetter.arrow e i₁) l') :
    IsForbiddenPair spec (DLetter.arrow e i₂) l' := by
  rcases (isForbiddenPair_iff spec _ _).mp h with ⟨u, hu, _, j, h₁, h₂⟩ | hbad
  · cases h₁
    exact (isForbiddenPair_iff spec _ _).mpr (Or.inl ⟨a, hu, i₂, j, rfl, h₂⟩)
  · rcases hbad with ⟨_, _, _, _, _, _, _, _, hbad, _⟩; cases hbad

private theorem ck1_single_of_not_forb {spec : ∀ u : V, IsRegularVertex u → Star u}
    {u : V} (x y : Star u) (p : NodPath V w spec)
    (hforb : ∀ hne : p.val.letters ≠ [],
      ¬ IsForbiddenPair spec (.arrow y.2 ⟨0, (w y.2).pos⟩) (p.val.letters.head hne)) :
    (∑ i : Fin (min (w x.2 : ℕ) (w y.2 : ℕ)),
      actLetterLin (k := k) (.ghost x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
        (actLetterLin (k := k) (.arrow y.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩)
          (Finsupp.single p 1))) =
      @ite _ (x = y) (Classical.propDecidable _)
        (actVertexLin (k := k) x.1 (Finsupp.single p 1)) 0 := by
  by_cases hmatch : y.1 = p.val.src
  · have hforb_all : ∀ (i : Fin (w y.2 : ℕ)) (hne : p.val.letters ≠ []),
        ¬ IsForbiddenPair spec (.arrow y.2 i) (p.val.letters.head hne) :=
      fun _ hne hf ↦ hforb hne (isForbiddenPair_arrow_change_idx hf)
    let i₀ : Fin (min (w x.2 : ℕ) (w y.2 : ℕ)) := ⟨0, lt_min (w x.2).pos (w y.2).pos⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : actLetterLin (k := k) (.ghost x.2 ⟨0, (w x.2).pos⟩)
        (actLetterLin (k := k) (.arrow y.2 ⟨0, (w y.2).pos⟩) (Finsupp.single p 1)) =
        (@ite _ (x = y) (Classical.propDecidable _) (Finsupp.single p 1) 0) -
          ∑ r : Fin (min (w x.2 : ℕ) (w y.2 : ℕ)),
            if 1 ≤ r.val then
              actLetterLin (k := k) (.ghost x.2 ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left _ _)⟩)
                (actLetterLin (k :=
                    k) (.arrow y.2 ⟨r.val, lt_of_lt_of_le r.isLt (min_le_right _ _)⟩)
                  (Finsupp.single p 1))
            else 0 := by
      have hm : (DLetter.arrow (w := w) y.2 ⟨0, (w y.2).pos⟩).tgt = p.val.src := hmatch
      rw [actLetterLin_single, actLetterSingle_of_not_forb hm (hforb_all _), actLetterLin_single]
      exact actLetterSingle_cons_ghost_arrow_zero x y p hmatch hforb
    have hrest :
        (∑ r : Fin (min (w x.2 : ℕ) (w y.2 : ℕ)),
          if 1 ≤ r.val then
            actLetterLin (k := k) (.ghost x.2 ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left _ _)⟩)
              (actLetterLin (k := k) (.arrow y.2 ⟨r.val, lt_of_lt_of_le r.isLt (min_le_right _ _)⟩)
                (Finsupp.single p 1))
          else 0) =
        ∑ r ∈ Finset.univ.erase i₀,
          actLetterLin (k := k) (.ghost x.2 ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left _ _)⟩)
            (actLetterLin (k := k) (.arrow y.2 ⟨r.val, lt_of_lt_of_le r.isLt (min_le_right _ _)⟩)
              (Finsupp.single p 1)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp only [i₀, Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hne0 : r.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
      simp [Nat.one_le_iff_ne_zero.mpr hne0]
    change actLetterLin (k := k) (.ghost x.2 ⟨0, (w x.2).pos⟩)
        (actLetterLin (k := k) (.arrow y.2 ⟨0, (w y.2).pos⟩) (Finsupp.single p 1)) + _ = _
    rw [h0, hrest, sub_add_cancel]
    split_ifs with hxy
    · subst hxy; rw [actVertexLin_single]; simp [hmatch]
    · rfl
  · have hzero : ∀ i : Fin (min (w x.2 : ℕ) (w y.2 : ℕ)),
        actLetterLin (k := k) (.ghost x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
          (actLetterLin (k := k) (.arrow y.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩)
            (Finsupp.single p 1)) = 0 := fun i ↦ by
      have hm : (DLetter.arrow (w := w) y.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩).tgt ≠
          p.val.src := hmatch
      rw [actLetterLin_single, actLetterSingle_of_ne hm, map_zero]
    rw [Finset.sum_eq_zero fun i _ ↦ hzero i]
    split_ifs with hxy
    · subst hxy; rw [actVertexLin_single]; simp [hmatch]
    · rfl

private theorem ck1_of_ne_spec {spec : ∀ u : V, IsRegularVertex u → Star u}
    {u : V} (x y : Star u) (hy : ∀ hu : IsRegularVertex u, y ≠ spec u hu)
    (m : NodPath V w spec →₀ k) :
    (∑ i : Fin (min (w x.2 : ℕ) (w y.2 : ℕ)),
      actLetterLin (k := k) (.ghost x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
        (actLetterLin (k := k) (.arrow y.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩) m)) =
      @ite _ (x = y) (Classical.propDecidable _) (actVertexLin (k := k) x.1 m) 0 := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m₁ m₂ ih₁ ih₂ =>
    simp only [map_add, Finset.sum_add_distrib, ih₁, ih₂]
    split_ifs <;> simp
  | single p c =>
    have hc : Finsupp.single p c = c • Finsupp.single p (1 : k) := by simp
    rw [hc]
    simp only [map_smul, ← Finset.smul_sum]
    rw [ck1_single_of_not_forb x y p fun _ ↦
      (isRightProtected_iff spec _).mp (isRightProtected_arrow_of_ne_spec spec y.2 _ hy) _]
    split_ifs <;> simp

private theorem star_eq_spec_of_forb {spec : ∀ u : V, IsRegularVertex u → Star u}
    {u : V} {y : Star u} {i : Fin (w y.2 : ℕ)} {l' : DLetter V w}
    (h : IsForbiddenPair spec (DLetter.arrow y.2 i) l') :
    ∃ (hu : IsRegularVertex u) (j : Fin (w (spec u hu).2 : ℕ)),
      y = spec u hu ∧ l' = DLetter.ghost (spec u hu).2 j := by
  rcases y with ⟨b, e⟩
  rcases (isForbiddenPair_iff spec _ _).mp h with ⟨u', hu', _, j, h₁, h₂⟩ | hbad
  · cases h₁
    exact ⟨hu', j, rfl, h₂⟩
  · rcases hbad with ⟨_, _, _, _, _, _, _, _, hbad, _⟩; cases hbad

private theorem act_ck1 {spec : ∀ u : V, IsRegularVertex u → Star u}
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    {u : V} (x y : Star u) :
    (∑ i : Fin (min (w x.2 : ℕ) (w y.2 : ℕ)),
      actLetterLin (k := k) (spec := spec)
        (.ghost x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩) *
      actLetterLin (k := k) (spec := spec)
        (.arrow y.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩)) =
      @ite _ (x = y) (Classical.propDecidable _) (actVertexLin x.1) 0 := by
  classical
  apply end_ext
  intro p
  rw [LinearMap.sum_apply]
  have hrhs : (@ite _ (x = y) (Classical.propDecidable _)
      (actVertexLin (k := k) (spec := spec) x.1) 0) (Finsupp.single p 1) =
      @ite _ (x = y) (Classical.propDecidable _)
        (actVertexLin (k := k) (spec := spec) x.1 (Finsupp.single p 1)) 0 := by
    split_ifs <;> rfl
  rw [hrhs]
  by_cases hcond : ∀ hne : p.val.letters ≠ [],
      ¬ IsForbiddenPair spec (.arrow y.2 ⟨0, (w y.2).pos⟩) (p.val.letters.head hne)
  · simpa only [mul_apply_eq_comp] using ck1_single_of_not_forb x y p hcond
  · push Not at hcond
    rcases hcond with ⟨hne, hforb⟩
    by_cases hmatch : y.1 = p.val.src
    · obtain ⟨hu', j, hy, h₂⟩ := star_eq_spec_of_forb hforb
      subst hy
      let q := p.tail hne
      have hqsrc : (DLetter.ghost (w := w) (spec u hu').2 j).tgt = q.val.src := by
        rw [NodPath.tail_val, DPath.tail_src, h₂]
      have hpcons : p.val = DPath.cons (.ghost (spec u hu').2 j) q.val hqsrc :=
        DPath.ext_of_src_letters hmatch.symm (by
          rw [DPath.cons_letters, NodPath.tail_val, DPath.tail_letters, ← h₂,
            List.cons_head_tail hne])
      have hqforb : ∀ hqne : q.val.letters ≠ [],
          ¬ IsForbiddenPair spec (.ghost (spec u hu').2 j) (q.val.letters.head hqne) :=
        ((isNodPath_cons_iff spec _ _ _).mp (hpcons ▸ p.property)).2
      have hp_eq : p = NodPath.cons (.ghost (spec u hu').2 j) q hqsrc hqforb :=
        Subtype.ext hpcons
      have hwx_le : (w x.2 : ℕ) ≤ (w (spec u hu').2 : ℕ) := by
        rw [hspec u hu']
        have hfin := (isRegularVertex_iff_nonempty_star.mp hu').2
        exact @le_vertexWeight_of_finite_star V _ w u x.1 hfin x.2
      have hstep : ∀ i : Fin (min (w x.2 : ℕ) (w (spec u hu').2 : ℕ)),
          actLetterLin (k := k) (.ghost x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
            (actLetterLin (k := k) (.arrow (spec u hu').2
              ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩) (Finsupp.single p 1)) =
          (@ite _ (i.val = j.val) (Classical.propDecidable _)
            (actLetterLin (k := k) (.ghost x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
              (Finsupp.single q 1)) 0) -
          ∑ z ∈ starFinset hu',
            @dite _ (z = spec u hu') (Classical.propDecidable _) (fun _ ↦ 0) (fun _ ↦
              if hi : i.val < (w z.2 : ℕ) then
                if hj : j.val < (w z.2 : ℕ) then
                  actLetterLin (k :=
                      k) (.ghost x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
                    (actLetterLin (k := k) (.arrow z.2 ⟨i.val, hi⟩)
                      (actLetterLin (k := k) (.ghost z.2 ⟨j.val, hj⟩) (Finsupp.single q 1)))
                else 0
              else 0) := fun i ↦ by
        rw [hp_eq, actLetterLin_single,
          actLetterSingle_cons_spec_arrow_ghost hu' _ j q hqsrc hqforb, map_sub, map_sum]
        congr 1
        · have hij : (⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩ = j) ↔ i.val = j.val :=
            Fin.ext_iff
          simp only [hij]; split_ifs <;> simp
        · refine Finset.sum_congr rfl fun z _ ↦ ?_
          split_ifs <;> simp
      simp only [mul_apply_eq_comp]
      simp_rw [hstep]
      rw [Finset.sum_sub_distrib, Finset.sum_comm]
      have hT1 : (∑ i : Fin (min (w x.2 : ℕ) (w (spec u hu').2 : ℕ)),
          @ite _ (i.val = j.val) (Classical.propDecidable _)
            (actLetterLin (k := k) (.ghost x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
              (Finsupp.single q 1)) 0) =
          if hj : j.val < (w x.2 : ℕ) then
            actLetterLin (k := k) (.ghost x.2 ⟨j.val, hj⟩) (Finsupp.single q 1)
          else 0 := by
        by_cases hj : j.val < (w x.2 : ℕ)
        · simp only [hj, ↓reduceDIte]
          let i_j : Fin (min (w x.2 : ℕ) (w (spec u hu').2 : ℕ)) := ⟨j.val, lt_min hj j.isLt⟩
          rw [Finset.sum_eq_single i_j]
          · simp [i_j]
          · intro i _ hne_ij
            have : i.val ≠ j.val := fun h ↦ hne_ij (Fin.ext h)
            simp [this]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        · simp only [hj, ↓reduceDIte]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have : i.val ≠ j.val := fun h ↦ hj (h ▸ lt_of_lt_of_le i.isLt (min_le_left _ _))
          simp [this]
      have hT2 : (∑ z ∈ starFinset hu',
          ∑ i : Fin (min (w x.2 : ℕ) (w (spec u hu').2 : ℕ)),
            @dite _ (z = spec u hu') (Classical.propDecidable _) (fun _ ↦ 0) (fun _ ↦
              if hi : i.val < (w z.2 : ℕ) then
                if hj : j.val < (w z.2 : ℕ) then
                  actLetterLin (k :=
                      k) (.ghost x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
                    (actLetterLin (k := k) (.arrow z.2 ⟨i.val, hi⟩)
                      (actLetterLin (k := k) (.ghost z.2 ⟨j.val, hj⟩) (Finsupp.single q 1)))
                else 0
              else 0)) =
          if x = spec u hu' then 0
          else if hj : j.val < (w x.2 : ℕ) then
            actLetterLin (k := k) (.ghost x.2 ⟨j.val, hj⟩) (Finsupp.single q 1)
          else 0 := by
        have hinner : ∀ z ∈ starFinset hu',
            (∑ i : Fin (min (w x.2 : ℕ) (w (spec u hu').2 : ℕ)),
              @dite _ (z = spec u hu') (Classical.propDecidable _) (fun _ ↦ 0) (fun _ ↦
                if hi : i.val < (w z.2 : ℕ) then
                  if hj : j.val < (w z.2 : ℕ) then
                    actLetterLin (k :=
                        k) (.ghost x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
                      (actLetterLin (k := k) (.arrow z.2 ⟨i.val, hi⟩)
                        (actLetterLin (k := k) (.ghost z.2 ⟨j.val, hj⟩) (Finsupp.single q 1)))
                  else 0
                else 0)) =
            @ite _ (z = x) (Classical.propDecidable _)
              (@ite _ (z = spec u hu') (Classical.propDecidable _) 0
                (if hj : j.val < (w z.2 : ℕ) then
                  actLetterLin (k := k) (.ghost z.2 ⟨j.val, hj⟩) (Finsupp.single q 1)
                else 0)) 0 := fun z _ ↦ by
          by_cases hz : z = spec u hu'
          · simp [hz]
          · simp only [hz, ↓reduceDIte, ↓reduceIte]
            by_cases hjz : j.val < (w z.2 : ℕ)
            · simp only [hjz, ↓reduceDIte]
              have hbij : (∑ i : Fin (min (w x.2 : ℕ) (w (spec u hu').2 : ℕ)),
                  if hi : i.val < (w z.2 : ℕ) then
                    actLetterLin (k :=
                        k) (.ghost x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
                      (actLetterLin (k := k) (.arrow z.2 ⟨i.val, hi⟩)
                        (actLetterLin (k := k) (.ghost z.2 ⟨j.val, hjz⟩) (Finsupp.single q 1)))
                  else 0) =
                  ∑ i : Fin (min (w x.2 : ℕ) (w z.2 : ℕ)),
                    actLetterLin (k :=
                        k) (.ghost x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
                      (actLetterLin (k := k)
                        (.arrow z.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩)
                        (actLetterLin (k :=
                            k) (.ghost z.2 ⟨j.val, hjz⟩) (Finsupp.single q 1))) := by
                rw [← Finset.sum_subset (Finset.filter_subset
                  (fun i : Fin (min (w x.2 : ℕ) (w (spec u hu').2 : ℕ)) ↦ i.val < (w z.2 : ℕ))
                  Finset.univ) (fun i _ hi ↦ by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                    simp [hi])]
                refine Finset.sum_bij
                  (fun i hi ↦ ⟨i.val, lt_min (lt_of_lt_of_le i.isLt (min_le_left _ _))
                    (Finset.mem_filter.mp hi).2⟩)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                  (fun r _ ↦ ⟨⟨r.val, lt_min (lt_of_lt_of_le r.isLt (min_le_left _ _))
                    (lt_of_lt_of_le (lt_of_lt_of_le r.isLt (min_le_left _ _)) hwx_le)⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      lt_of_lt_of_le r.isLt (min_le_right _ _)⟩, rfl⟩)
                  fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
              rw [hbij, ck1_of_ne_spec x z (fun _ ↦ hz)]
              by_cases hxz : z = x
              · subst hxz
                have hsrc := DFunLike.congr_fun
                  (actVertexLin_comp_actLetterLin (k := k) (spec := spec)
                    (.ghost z.2 ⟨j.val, hjz⟩)) (Finsupp.single q 1)
                simpa using hsrc
              · have hne' : x ≠ z := fun h ↦ hxz h.symm
                simp [hxz, hne']
            · simp [hjz]
        rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single x]
        · simp
        · intro z _ hzx; simp [hzx]
        · exact fun h ↦ absurd (mem_starFinset hu' x) h
      rw [hT1, hT2]
      by_cases hx : x = spec u hu'
      · subst hx
        simp only [↓reduceIte, j.isLt, ↓reduceDIte, sub_zero]
        rw [actLetterLin_single, actLetterSingle_of_not_forb hqsrc hqforb, ← hp_eq,
          actVertexLin_single]
        simp [hmatch]
      · simp [hx]
    · have hzero : ∀ i : Fin (min (w x.2 : ℕ) (w y.2 : ℕ)),
          actLetterLin (k := k) (.ghost x.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
            (actLetterLin (k := k) (.arrow y.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩)
              (Finsupp.single p 1)) = 0 := fun i ↦ by
        have hm : (DLetter.arrow (w :=
            w) y.2 ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩).tgt ≠
            p.val.src := hmatch
        rw [actLetterLin_single, actLetterSingle_of_ne hm, map_zero]
      simp only [mul_apply_eq_comp]
      rw [Finset.sum_eq_zero fun i _ ↦ hzero i]
      split_ifs with hxy
      · subst hxy; rw [actVertexLin_single]; simp [hmatch]
      · rfl

/-! #### Relation (iv) verification -/

private theorem ck2_single_of_not_forb {spec : ∀ u : V, IsRegularVertex u → Star u}
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    {u : V} (hu : IsRegularVertex u) (i j : Fin (vertexWeight w u)) (p : NodPath V w spec)
    (hforb : ∀ (x : Star u) (hj : j.val < (w x.2 : ℕ)) (hne : p.val.letters ≠ []),
      ¬ IsForbiddenPair spec (.ghost x.2 ⟨j.val, hj⟩) (p.val.letters.head hne)) :
    (∑ x ∈ starFinset hu,
      (if hi : i.val < (w x.2 : ℕ) then actLetterLin (k := k) (.arrow x.2 ⟨i.val, hi⟩) else 0)
        ((if hj : j.val < (w x.2 : ℕ) then actLetterLin (k := k) (.ghost x.2 ⟨j.val, hj⟩) else 0)
          (Finsupp.single p 1))) =
      if i = j then actVertexLin (k := k) u (Finsupp.single p 1) else 0 := by
  classical
  by_cases hmatch : u = p.val.src
  · let e := spec u hu
    have hi_e : i.val < (w e.2 : ℕ) := (hspec u hu).symm ▸ i.isLt
    have hj_e : j.val < (w e.2 : ℕ) := (hspec u hu).symm ▸ j.isLt
    rw [← Finset.add_sum_erase _ _ (mem_starFinset hu e)]
    simp only [hi_e, hj_e, ↓reduceDIte]
    have he : actLetterLin (k := k) (.arrow e.2 ⟨i.val, hi_e⟩)
        (actLetterLin (k := k) (.ghost e.2 ⟨j.val, hj_e⟩) (Finsupp.single p 1)) =
        (if i = j then Finsupp.single p 1 else 0) -
          ∑ x ∈ starFinset hu,
            @dite _ (x = e) (Classical.propDecidable _) (fun _ ↦ 0) (fun _ ↦
              if hi : i.val < (w x.2 : ℕ) then
                if hj : j.val < (w x.2 : ℕ) then
                  actLetterLin (k := k) (.arrow x.2 ⟨i.val, hi⟩)
                    (actLetterLin (k := k) (.ghost x.2 ⟨j.val, hj⟩) (Finsupp.single p 1))
                else 0
              else 0) := by
      have hm : (DLetter.ghost (w := w) e.2 ⟨j.val, hj_e⟩).tgt = p.val.src := hmatch
      rw [actLetterLin_single, actLetterSingle_of_not_forb hm (hforb e hj_e), actLetterLin_single]
      have h := actLetterSingle_cons_spec_arrow_ghost (k := k) hu ⟨i.val, hi_e⟩ ⟨j.val, hj_e⟩ p hm
        (hforb e hj_e)
      have hij : (⟨i.val, hi_e⟩ = (⟨j.val, hj_e⟩ : Fin (w e.2 : ℕ))) ↔ i = j := by
        simp [Fin.ext_iff]
      rw [h]
      congr 1
      by_cases h' : i = j <;> simp [hij, h']
    have hrest :
        (∑ x ∈ starFinset hu,
          @dite _ (x = e) (Classical.propDecidable _) (fun _ ↦ 0) (fun _ ↦
            if hi : i.val < (w x.2 : ℕ) then
              if hj : j.val < (w x.2 : ℕ) then
                actLetterLin (k := k) (.arrow x.2 ⟨i.val, hi⟩)
                  (actLetterLin (k := k) (.ghost x.2 ⟨j.val, hj⟩) (Finsupp.single p 1))
              else 0
            else 0)) =
        ∑ x ∈ (starFinset hu).erase e,
          (if hi : i.val < (w x.2 : ℕ) then actLetterLin (k := k) (.arrow x.2 ⟨i.val, hi⟩) else 0)
            ((if hj : j.val < (w x.2 : ℕ) then actLetterLin (k :=
                k) (.ghost x.2 ⟨j.val, hj⟩) else 0)
              (Finsupp.single p 1)) := by
      rw [← Finset.add_sum_erase _ _ (mem_starFinset hu e)]
      simp only [↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxne : x ≠ e := (Finset.mem_erase.mp hx).1
      simp only [hxne, ↓reduceDIte]
      split_ifs <;> simp
    rw [he, hrest, sub_add_cancel]
    split_ifs <;> simp [actVertexLin_single, hmatch]
  · rw [Finset.sum_eq_zero fun x _ ↦ ?_]
    · simp [actVertexLin_single, hmatch]
    · split_ifs with hi hj
      · have hm : (DLetter.ghost (w := w) x.2 ⟨j.val, hj⟩).tgt ≠ p.val.src := hmatch
        rw [actLetterLin_single, actLetterSingle_of_ne hm, map_zero]
      all_goals simp

private theorem ck2_of_j_pos {spec : ∀ u : V, IsRegularVertex u → Star u}
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    {u : V} (hu : IsRegularVertex u) (i j : Fin (vertexWeight w u)) (hj : 1 ≤ j.val)
    (m : NodPath V w spec →₀ k) :
    (∑ x ∈ starFinset hu,
      (if hi : i.val < (w x.2 : ℕ) then actLetterLin (k := k) (.arrow x.2 ⟨i.val, hi⟩) else 0)
        ((if hjx : j.val < (w x.2 : ℕ) then actLetterLin (k := k) (.ghost x.2 ⟨j.val, hjx⟩) else 0)
          m)) =
      if i = j then actVertexLin (k := k) u m else 0 := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m₁ m₂ ih₁ ih₂ =>
    simp only [map_add, Finset.sum_add_distrib, ih₁, ih₂]
    split_ifs <;> simp
  | single p c =>
    have hc : Finsupp.single p c = c • Finsupp.single p (1 : k) := by simp
    rw [hc]
    simp only [map_smul, ← Finset.smul_sum]
    rw [ck2_single_of_not_forb hspec hu i j p fun x hjx _ ↦
      (isRightProtected_iff spec _).mp (isRightProtected_ghost_of_pos spec x.2 hj) _]
    split_ifs <;> simp

private theorem act_ck2 {spec : ∀ u : V, IsRegularVertex u → Star u}
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    {u : V} (hu : IsRegularVertex u) (i j : Fin (vertexWeight w u)) :
    (∑ x ∈ starFinset hu,
      (if hi : i.val < (w x.2 : ℕ) then actLetterLin (k := k) (spec :=
          spec) (.arrow x.2 ⟨i.val, hi⟩)
        else 0) *
      (if hj : j.val < (w x.2 : ℕ) then actLetterLin (k := k) (spec :=
          spec) (.ghost x.2 ⟨j.val, hj⟩)
        else 0)) =
      if i = j then actVertexLin u else 0 := by
  classical
  apply end_ext
  intro p
  rw [LinearMap.sum_apply]
  have hrhs : (if i = j then actVertexLin (k := k) (spec := spec) u else 0) (Finsupp.single p 1) =
      if i = j then actVertexLin (k := k) (spec := spec) u (Finsupp.single p 1) else 0 := by
    split_ifs <;> rfl
  rw [hrhs]
  by_cases hcond : ∀ (x : Star u) (hj : j.val < (w x.2 : ℕ)) (hne : p.val.letters ≠ []),
      ¬ IsForbiddenPair spec (.ghost x.2 ⟨j.val, hj⟩) (p.val.letters.head hne)
  · simpa only [mul_apply_eq_comp] using ck2_single_of_not_forb hspec hu i j p hcond
  · push Not at hcond
    rcases hcond with ⟨x₀, hj₀, hne, hforb⟩
    by_cases hmatch : u = p.val.src
    · rcases (isForbiddenPair_iff spec _ _).mp hforb with
          hbad | ⟨_, _, a₂, b₂, _, f, _, j', h₁, h₂, hj0, hj'0⟩
      · rcases hbad with ⟨_, _, _, _, hbad, _⟩; cases hbad
      · have hj0' : j.val = 0 := by
          have : (DLetter.ghost x₀.2 ⟨j.val, hj₀⟩) = DLetter.ghost _ _ := h₁
          cases this; exact hj0
        have ha₂ : a₂ = u := by
          have hp_src : (p.val.letters.head hne).src = p.val.src := by
            rcases p with ⟨⟨sp, tp, ls, hc⟩, _⟩
            cases ls with
            | nil => exact absurd rfl hne
            | cons l _ => exact hc.1
          rw [h₂] at hp_src
          exact hp_src.trans hmatch.symm
        subst a₂
        let y : Star u := ⟨b₂, f⟩
        have hj'eq : j' = ⟨0, (w y.2).pos⟩ := Fin.ext hj'0
        subst hj'eq
        let q := p.tail hne
        have hqsrc : (DLetter.arrow (w := w) y.2 ⟨0, (w y.2).pos⟩).tgt = q.val.src := by
          rw [NodPath.tail_val, DPath.tail_src, h₂]
        have hpcons : p.val = DPath.cons (.arrow y.2 ⟨0, (w y.2).pos⟩) q.val hqsrc :=
          DPath.ext_of_src_letters hmatch.symm (by
            rw [DPath.cons_letters, NodPath.tail_val, DPath.tail_letters, ← h₂,
              List.cons_head_tail hne])
        have hqforb : ∀ hqne : q.val.letters ≠ [],
            ¬ IsForbiddenPair spec (.arrow y.2 ⟨0, (w y.2).pos⟩) (q.val.letters.head hqne) :=
          ((isNodPath_cons_iff spec _ _ _).mp (hpcons ▸ p.property)).2
        have hp_eq : p = NodPath.cons (.arrow y.2 ⟨0, (w y.2).pos⟩) q hqsrc hqforb :=
          Subtype.ext hpcons
        have hfin : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
        have hwy_le : (w y.2 : ℕ) ≤ vertexWeight w u :=
          @le_vertexWeight_of_finite_star V _ w u y.1 hfin y.2
        have hstep : ∀ x ∈ starFinset hu,
            (if hi : i.val < (w x.2 : ℕ) then actLetterLin (k := k) (.arrow x.2 ⟨i.val, hi⟩) else 0)
              ((if hj : j.val < (w x.2 : ℕ) then actLetterLin (k :=
                  k) (.ghost x.2 ⟨j.val, hj⟩) else 0)
                (Finsupp.single p 1)) =
            (@ite _ (x = y) (Classical.propDecidable _)
              (if hi : i.val < (w x.2 : ℕ) then
                actLetterLin (k := k) (.arrow x.2 ⟨i.val, hi⟩) (Finsupp.single q 1)
              else 0) 0) -
            ∑ r : Fin (w y.2 : ℕ),
              if 1 ≤ r.val then
                (if hi : i.val < (w x.2 : ℕ) then
                  actLetterLin (k := k) (.arrow x.2 ⟨i.val, hi⟩) else 0)
                  ((if hrx : r.val < (w x.2 : ℕ) then
                    actLetterLin (k := k) (.ghost x.2 ⟨r.val, hrx⟩) else 0)
                    (actLetterLin (k := k) (.arrow y.2 r) (Finsupp.single q 1)))
              else 0 := fun x _ ↦ by
          have hjx : j.val < (w x.2 : ℕ) := by rw [hj0']; exact (w x.2).pos
          simp only [hjx, ↓reduceDIte]
          have hgx : actLetterLin (k := k) (.ghost x.2 ⟨j.val, hjx⟩) (Finsupp.single p 1) =
              (@ite _ (x = y) (Classical.propDecidable _) (Finsupp.single q 1) 0) -
                ∑ r : Fin (min (w x.2 : ℕ) (w y.2 : ℕ)),
                  if 1 ≤ r.val then
                    actLetterLin (k :=
                        k) (.ghost x.2 ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left _ _)⟩)
                      (actLetterLin (k := k)
                        (.arrow y.2 ⟨r.val, lt_of_lt_of_le r.isLt (min_le_right _ _)⟩)
                        (Finsupp.single q 1))
                  else 0 := by
            have hjeq : (⟨j.val, hjx⟩ : Fin (w x.2 : ℕ)) = ⟨0, (w x.2).pos⟩ := Fin.ext hj0'
            rw [hjeq, hp_eq, actLetterLin_single]
            exact actLetterSingle_cons_ghost_arrow_zero x y q hqsrc hqforb
          rw [hgx, map_sub]
          congr 1
          · split_ifs <;> simp
          · rw [map_sum]
            rw [← Finset.sum_subset (Finset.filter_subset
              (fun r : Fin (w y.2 : ℕ) ↦ r.val < (w x.2 : ℕ)) Finset.univ) (fun r _ hr ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                simp [hr])]
            refine Finset.sum_bij
              (fun r _ ↦ ⟨r.val, lt_of_lt_of_le r.isLt (min_le_right _ _)⟩)
              (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_lt_of_le r.isLt (min_le_left _ _)⟩)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun r hr ↦ ⟨⟨r.val, lt_min (Finset.mem_filter.mp hr).2 r.isLt⟩,
                Finset.mem_univ _, rfl⟩)
              fun r _ ↦ ?_
            have hrx : r.val < (w x.2 : ℕ) := lt_of_lt_of_le r.isLt (min_le_left _ _)
            simp only [hrx, ↓reduceDIte]
            split_ifs <;> simp
        simp only [mul_apply_eq_comp]
        rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, Finset.sum_comm]
        have hU1 : (∑ x ∈ starFinset hu,
            @ite _ (x = y) (Classical.propDecidable _)
              (if hi : i.val < (w x.2 : ℕ) then
                actLetterLin (k := k) (.arrow x.2 ⟨i.val, hi⟩) (Finsupp.single q 1)
              else 0) 0) =
            if hi : i.val < (w y.2 : ℕ) then
              actLetterLin (k := k) (.arrow y.2 ⟨i.val, hi⟩) (Finsupp.single q 1)
            else 0 := by
          rw [Finset.sum_eq_single y]
          · simp
          · intro x _ hxy; simp [hxy]
          · exact fun h ↦ absurd (mem_starFinset hu y) h
        have hU2 : (∑ r : Fin (w y.2 : ℕ),
            ∑ x ∈ starFinset hu,
              if 1 ≤ r.val then
                (if hi : i.val < (w x.2 : ℕ) then
                  actLetterLin (k := k) (.arrow x.2 ⟨i.val, hi⟩) else 0)
                  ((if hrx : r.val < (w x.2 : ℕ) then
                    actLetterLin (k := k) (.ghost x.2 ⟨r.val, hrx⟩) else 0)
                    (actLetterLin (k := k) (.arrow y.2 r) (Finsupp.single q 1)))
              else 0) =
            if 1 ≤ i.val then
              if hi : i.val < (w y.2 : ℕ) then
                actLetterLin (k := k) (.arrow y.2 ⟨i.val, hi⟩) (Finsupp.single q 1)
              else 0
            else 0 := by
          have hinner : ∀ r : Fin (w y.2 : ℕ),
              (∑ x ∈ starFinset hu,
                if 1 ≤ r.val then
                  (if hi : i.val < (w x.2 : ℕ) then
                    actLetterLin (k := k) (.arrow x.2 ⟨i.val, hi⟩) else 0)
                    ((if hrx : r.val < (w x.2 : ℕ) then
                      actLetterLin (k := k) (.ghost x.2 ⟨r.val, hrx⟩) else 0)
                      (actLetterLin (k := k) (.arrow y.2 r) (Finsupp.single q 1)))
                else 0) =
              if 1 ≤ r.val then
                if i.val = r.val then
                  actLetterLin (k := k) (.arrow y.2 r) (Finsupp.single q 1)
                else 0
              else 0 := fun r ↦ by
            by_cases hr : 1 ≤ r.val
            · simp only [hr, ↓reduceIte]
              let r' : Fin (vertexWeight w u) := ⟨r.val, lt_of_lt_of_le r.isLt hwy_le⟩
              rw [ck2_of_j_pos hspec hu i r' hr]
              have hir : (i = r') ↔ i.val = r.val := Fin.ext_iff
              simp only [hir]
              split_ifs
              · have hsrc := DFunLike.congr_fun
                  (actVertexLin_comp_actLetterLin (k := k) (spec := spec) (.arrow y.2 r))
                  (Finsupp.single q 1)
                simpa using hsrc
              · rfl
            · simp [hr]
          rw [Finset.sum_congr rfl fun r _ ↦ hinner r]
          by_cases h1 : 1 ≤ i.val
          · simp only [h1, ↓reduceIte]
            by_cases hi : i.val < (w y.2 : ℕ)
            · simp only [hi, ↓reduceDIte]
              rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin (w y.2 : ℕ))]
              · simp [h1]
              · intro r _ hne_ri
                have : i.val ≠ r.val := fun h ↦ hne_ri (Fin.ext h.symm)
                simp [this]
              · exact fun h ↦ absurd (Finset.mem_univ _) h
            · simp only [hi, ↓reduceDIte]
              refine Finset.sum_eq_zero fun r _ ↦ ?_
              have : i.val ≠ r.val := fun h ↦ hi (h ▸ r.isLt)
              simp [this]
          · simp only [h1, ↓reduceIte]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            split_ifs with hr hir
            · exact absurd (hir ▸ hr) h1
            · rfl
            · rfl
        rw [hU1, hU2]
        by_cases hi0 : i.val = 0
        · have hij : i = j := Fin.ext (hi0.trans hj0'.symm)
          have h1 : ¬ (1 ≤ i.val) := by omega
          have hi : i.val < (w y.2 : ℕ) := by rw [hi0]; exact (w y.2).pos
          have hieq : (⟨i.val, hi⟩ : Fin (w y.2 : ℕ)) = ⟨0, (w y.2).pos⟩ := Fin.ext hi0
          simp only [h1, ↓reduceIte, hi, ↓reduceDIte, sub_zero, hieq]
          rw [hij]
          simp only [↓reduceIte]
          rw [actLetterLin_single, actLetterSingle_of_not_forb hqsrc hqforb, ← hp_eq,
            actVertexLin_single]
          simp only [hmatch, ↓reduceIte]
        · have hij : i ≠ j := fun h ↦ hi0 ((congrArg Fin.val h).trans hj0')
          have h1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi0
          simp [hij, h1]
    · simp only [mul_apply_eq_comp]
      rw [Finset.sum_eq_zero fun x _ ↦ ?_]
      · simp [actVertexLin_single, hmatch]
      · split_ifs with hi hj
        · have hm : (DLetter.ghost (w := w) x.2 ⟨j.val, hj⟩).tgt ≠ p.val.src := hmatch
          rw [actLetterLin_single, actLetterSingle_of_ne hm, map_zero]
        all_goals simp

/-! #### Bundled left-regular representation `leftRegularRep` -/

namespace WeightedLeavittPathAlgebra

variable (k V w)

/-- Faithful left-regular representation
`WeightedLeavittPathAlgebra k V w →ₙₐ[k] Module.End k (NodPath V w spec →₀ k)`
associated to any valid choice of special edges `spec`. -/
noncomputable def leftRegularRep (spec : ∀ u : V, IsRegularVertex u → Star u)
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u) :
    WeightedLeavittPathAlgebra k V w →ₙₐ[k] Module.End k (NodPath V w spec →₀ k) :=
  lift
    (vp := fun u ↦ actVertexLin (k := k) (spec := spec) u)
    (ep := fun _ _ e i ↦ actLetterLin (k := k) (spec := spec) (.arrow e i))
    (gp := fun _ _ e i ↦ actLetterLin (k := k) (spec := spec) (.ghost e i))
    (h_idem := fun u ↦ end_ext fun p ↦ by
      change actVertexLin u (actVertexLin u (Finsupp.single p 1)) =
        actVertexLin u (Finsupp.single p 1)
      rw [actVertexLin_single]; split_ifs with h <;> simp [actVertexLin_single, h])
    (h_orth := fun u v huv ↦ end_ext fun p ↦ by
      change actVertexLin u (actVertexLin v (Finsupp.single p 1)) = 0
      rw [actVertexLin_single]; split_ifs with h
      · rw [actVertexLin_single]; simp [h ▸ huv]
      · simp)
    (h_ve := fun _ _ e i ↦ actVertexLin_comp_actLetterLin (.arrow e i))
    (h_ev := fun _ _ e i ↦ actLetterLin_comp_actVertexLin (.arrow e i))
    (h_vg := fun _ _ e i ↦ actVertexLin_comp_actLetterLin (.ghost e i))
    (h_gv := fun _ _ e i ↦ actLetterLin_comp_actVertexLin (.ghost e i))
    (h_ck1_diag := fun a b e ↦ by
      have h := act_ck1 (k := k) (spec := spec) hspec (⟨b, e⟩ : Star a) ⟨b, e⟩
      simp only [↓reduceIte] at h
      exact (Fin.sum_congr' (fun i : Fin (w e : ℕ) ↦
        actLetterLin (k := k) (spec := spec) (.ghost e i) *
        actLetterLin (k := k) (spec := spec) (.arrow e i)) (min_self (w e : ℕ))).symm.trans h)
    (h_ck1_off := fun _ x y hne ↦ by
      simpa [hne] using act_ck1 (k := k) (spec := spec) hspec x y)
    (h_ck2 := fun _ hu i j ↦ act_ck2 (k := k) (spec := spec) hspec hu i j)

variable {k V w}

@[simp, grind =] theorem leftRegularRep_vertex (spec : ∀ u : V, IsRegularVertex u → Star u)
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    (u : V) (p : NodPath V w spec) :
    leftRegularRep k V w spec hspec (vertex u) (Finsupp.single p 1) =
      @ite _ (u = p.val.src) (Classical.propDecidable _) (Finsupp.single p 1) 0 := by
  have h : leftRegularRep k V w spec hspec (vertex u) = actVertexLin (k := k) (spec := spec) u :=
    lift_vertex ..
  rw [h, actVertexLin_single]

private theorem leftRegularRep_letter (spec : ∀ u : V, IsRegularVertex u → Star u)
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    (l : DLetter V w) :
    leftRegularRep k V w spec hspec (l.eval k) = actLetterLin (k := k) (spec := spec) l := by
  cases l with
  | arrow e i => rw [DLetter.eval_arrow]; exact lift_arrow ..
  | ghost e i => rw [DLetter.eval_ghost]; exact lift_ghost ..

/-- Key faithfulness identity: `leftRegularRep (p.val.eval k)` sends the target vertex basis
element `single (NodPath.vertex p.val.tgt) 1` to `single p 1`. -/
theorem leftRegularRep_eval_single_vertex (spec : ∀ u : V, IsRegularVertex u → Star u)
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    (p : NodPath V w spec) :
    leftRegularRep k V w spec hspec (p.val.eval k)
      (Finsupp.single (NodPath.vertex p.val.tgt) 1) = Finsupp.single p 1 := by
  rcases p with ⟨d, hd⟩
  induction hn : d.length using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    by_cases hnil : d.letters = []
    · have hdv : (⟨d, hd⟩ : NodPath V w spec) = NodPath.vertex d.src :=
        Subtype.ext (DPath.eq_vertex_of_letters_nil hnil)
      rw [hdv]
      simp
    · let l := d.letters.head hnil
      let q : NodPath V w spec := ⟨d.tail hnil, isNodPath_tail hd hnil⟩
      have hqtgt : l.tgt = q.val.src := rfl
      have hcons : d = DPath.cons l q.val hqtgt := (DPath.cons_head_tail d hnil).symm
      have hforb : ∀ hqne : q.val.letters ≠ [],
          ¬ IsForbiddenPair spec l (q.val.letters.head hqne) :=
        ((isNodPath_cons_iff spec l q.val hqtgt).mp (hcons ▸ hd)).2
      have hlt : q.val.length < n := by
        have hpos : 0 < d.length := List.length_pos_iff.mpr hnil
        rw [← hn]; simp only [q, DPath.tail_length]; omega
      have hih := ih q.val.length hlt q.val q.property rfl
      have hpeq : (⟨d, hd⟩ : NodPath V w spec) = NodPath.cons l q hqtgt hforb := Subtype.ext hcons
      rw [hpeq]
      rw [NodPath.cons_val, DPath.cons_tgt, DPath.eval_cons, map_mul, mul_apply_eq_comp, hih,
        leftRegularRep_letter, actLetterLin_single, actLetterSingle_of_not_forb hqtgt hforb]

/-- `leftRegularRep (p.val.eval k)` annihilates `single (NodPath.vertex u) 1` when
`p.val.tgt ≠ u`. -/
theorem leftRegularRep_eval_single_vertex_of_ne (spec : ∀ u : V, IsRegularVertex u → Star u)
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    (p : NodPath V w spec) {u : V} (h : p.val.tgt ≠ u) :
    leftRegularRep k V w spec hspec (p.val.eval k)
      (Finsupp.single (NodPath.vertex u) 1) = 0 := by
  have hfix : leftRegularRep k V w spec hspec (vertex u) (Finsupp.single (NodPath.vertex u) 1) =
      Finsupp.single (NodPath.vertex u) 1 := by simp
  rw [← hfix, ← mul_apply_eq_comp, ← map_mul, DPath.eval_mul_vertex_of_ne h, map_zero,
    LinearMap.zero_apply]

end WeightedLeavittPathAlgebra

/-! ### 2. Evaluation compatibility and Hazrat–Preusser Basis Theorem -/

variable (k) in
private noncomputable def evalNodPathLin (spec : ∀ u : V, IsRegularVertex u → Star u) :
    (NodPath V w spec →₀ k) →ₗ[k] WeightedLeavittPathAlgebra k V w :=
  Finsupp.linearCombination k (fun p : NodPath V w spec ↦ p.val.eval k)

private theorem evalNodPathLin_single (spec : ∀ u : V, IsRegularVertex u → Star u)
    (p : NodPath V w spec) :
    evalNodPathLin k spec (Finsupp.single p 1) = p.val.eval k := by
  simp [evalNodPathLin]

private theorem evalNodPathLin_prependProtectedLin {spec : ∀ u : V, IsRegularVertex u → Star u}
    (l : DLetter V w) (hl : IsRightProtected spec l) (m : NodPath V w spec →₀ k) :
    evalNodPathLin k spec (prependProtectedLin l hl m) = l.eval k * evalNodPathLin k spec m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m₁ m₂ ih₁ ih₂ => simp [ih₁, ih₂, mul_add]
  | single p c =>
    have hc : Finsupp.single p c = c • Finsupp.single p (1 : k) := by simp
    rw [hc, map_smul, map_smul, map_smul, mul_smul_comm, prependProtectedLin_single,
      prependProtectedSingle, evalNodPathLin_single]
    congr 1
    split_ifs with h
    · rw [evalNodPathLin_single, NodPath.consOfRightProtected_val, DPath.eval_cons]
    · rw [map_zero, ← DLetter.eval_mul_vertex (k := k) l, ← DPath.vertex_mul_eval (k := k) p.val,
        mul_assoc, ← mul_assoc (WeightedLeavittPathAlgebra.vertex l.tgt),
        WeightedLeavittPathAlgebra.vertex_mul_vertex_of_ne h, zero_mul, mul_zero]

private theorem evalNodPathLin_actLetterSingle {spec : ∀ u : V, IsRegularVertex u → Star u}
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u) :
    ∀ (l : DLetter V w) (p : NodPath V w spec),
      evalNodPathLin k spec (actLetterSingle l p) = l.eval k * p.val.eval k := by
  classical
  intro l p
  induction hn : p.val.length using Nat.strong_induction_on generalizing l p with
  | ind n ih =>
    rw [actLetterSingle]
    by_cases hmatch : l.tgt = p.val.src
    · simp only [hmatch, ↓reduceDIte]
      by_cases hnil : p.val.letters = []
      · simp only [hnil, ↓reduceDIte, evalNodPathLin_single, NodPath.cons_val, DPath.eval_cons]
      · simp only [hnil, ↓reduceDIte]
        by_cases hforb : IsForbiddenPair spec l (p.val.letters.head hnil)
        · simp only [hforb, ↓reduceDIte]
          have hpos : 0 < p.val.length := List.length_pos_iff.mpr hnil
          have hlt : (p.tail hnil).val.length < n := by
            rw [← hn, NodPath.tail_val, DPath.tail_length]; omega
          have hpeval : p.val.eval k =
              (p.val.letters.head hnil).eval k * (p.tail hnil).val.eval k := by
            have hcons := (DPath.cons_head_tail p.val hnil).symm
            conv_lhs => rw [hcons]
            exact DPath.eval_cons (p.val.letters.head hnil) (p.val.tail hnil) rfl
          have hqsrc : (p.val.letters.head hnil).tgt = (p.tail hnil).val.src := rfl
          have hp_head_src : (p.val.letters.head hnil).src = p.val.src := by
            rcases p with ⟨⟨sp, tp, ls, hc⟩, _⟩
            cases ls with
            | nil => exact absurd rfl hnil
            | cons _ _ => exact hc.1
          generalize hl' : p.val.letters.head hnil = l' at hforb hpeval hqsrc hp_head_src ⊢
          cases l with
          | @arrow a _ e i =>
            cases l' with
            | arrow _ _ => exact False.elim (not_isForbiddenPair_arrow_arrow spec _ _ _ _ hforb)
            | ghost f j =>
              rcases (isForbiddenPair_iff spec _ _).mp hforb with ⟨u, hu', i', j', h₁, h₂⟩ | hbad
              · cases h₁; cases h₂
                have hw : (w (spec a hu').2 : ℕ) = vertexWeight w a := hspec a hu'
                have hck := WeightedLeavittPathAlgebra.sum_arrow_mul_ghost (k := k) (w := w) hu'
                  ⟨i'.val, hw ▸ i'.isLt⟩ ⟨j'.val, hw ▸ j'.isLt⟩
                change (∑ x ∈ starFinset hu', _) = _ at hck
                rw [← Finset.add_sum_erase _ _ (mem_starFinset hu' (spec a hu'))] at hck
                simp only [i'.isLt, j'.isLt, ↓reduceDIte] at hck
                have hspeceq : WeightedLeavittPathAlgebra.arrow (k := k) (spec a hu').2 i' *
                    WeightedLeavittPathAlgebra.ghost (spec a hu').2 j' =
                    (if i'.val = j'.val then WeightedLeavittPathAlgebra.vertex a else 0) -
                    ∑ x ∈ (starFinset hu').erase (spec a hu'),
                      (if hi : i'.val < (w x.2 : ℕ) then
                        WeightedLeavittPathAlgebra.arrow x.2 ⟨i'.val, hi⟩ else 0) *
                      (if hj : j'.val < (w x.2 : ℕ) then
                        WeightedLeavittPathAlgebra.ghost x.2 ⟨j'.val, hj⟩ else 0) := by
                  have hij : (⟨i'.val, hw ▸ i'.isLt⟩ =
                      (⟨j'.val, hw ▸ j'.isLt⟩ : Fin (vertexWeight w a))) ↔
                      i'.val = j'.val := Fin.ext_iff
                  simp only [hij] at hck
                  exact eq_sub_of_add_eq hck
                rw [map_sub, map_sum, hpeval, ← mul_assoc, DLetter.eval_arrow, DLetter.eval_ghost,
                  hspeceq, sub_mul, Finset.sum_mul]
                congr 1
                · split_ifs
                  · dsimp only [DLetter.tgt_ghost] at hqsrc
                    rw [evalNodPathLin_single, hqsrc, DPath.vertex_mul_eval]
                  · simp
                · rw [← Finset.add_sum_erase _ _ (mem_starFinset hu' (spec a hu'))]
                  simp only [↓reduceDIte, map_zero, zero_add]
                  refine Finset.sum_congr rfl fun x hx ↦ ?_
                  have hxne : x ≠ spec a hu' := (Finset.mem_erase.mp hx).1
                  simp only [hxne, ↓reduceDIte]
                  split_ifs with hi hj
                  · rw [evalNodPathLin_prependProtectedLin, ih _ hlt _ _ rfl, DLetter.eval_arrow,
                      DLetter.eval_ghost, mul_assoc]
                  all_goals simp
              · rcases hbad with ⟨_, _, _, _, _, _, _, _, hbad, _⟩; cases hbad
          | ghost e i =>
            cases l' with
            | ghost _ _ => exact False.elim (not_isForbiddenPair_ghost_ghost spec _ _ _ _ hforb)
            | arrow f j =>
              rcases (isForbiddenPair_ghost_arrow_iff spec e i f j).mp hforb with ⟨hi0, hj0⟩
              dsimp only [DLetter.tgt_ghost] at hmatch
              dsimp only [DLetter.src_arrow] at hp_head_src
              have haeq' : _ = _ := hmatch.trans hp_head_src.symm
              subst haeq'
              rename_i a b₁ b₂
              have hieq : i = ⟨0, (w e).pos⟩ := Fin.ext hi0
              have hjeq : j = ⟨0, (w f).pos⟩ := Fin.ext hj0
              subst hieq; subst hjeq
              let x : Star a := ⟨b₁, e⟩
              let y : Star a := ⟨b₂, f⟩
              have hck := WeightedLeavittPathAlgebra.sum_ghost_mul_arrow (k := k) (w := w) x y
              let r₀ : Fin (min (w e : ℕ) (w f : ℕ)) := ⟨0, lt_min (w e).pos (w f).pos⟩
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)] at hck
              have h0eq : WeightedLeavittPathAlgebra.ghost (k := k) e ⟨0, (w e).pos⟩ *
                  WeightedLeavittPathAlgebra.arrow f ⟨0, (w f).pos⟩ =
                  (if x = y then WeightedLeavittPathAlgebra.vertex b₁ else 0) -
                  ∑ r ∈ Finset.univ.erase r₀,
                    WeightedLeavittPathAlgebra.ghost (k := k) e
                      ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left _ _)⟩ *
                    WeightedLeavittPathAlgebra.arrow f
                      ⟨r.val, lt_of_lt_of_le r.isLt (min_le_right _ _)⟩ :=
                eq_sub_of_add_eq hck
              rw [map_sub, map_sum, hpeval, ← mul_assoc, DLetter.eval_ghost, DLetter.eval_arrow,
                h0eq, sub_mul, Finset.sum_mul]
              congr 1
              · have hxy : (DLetter.arrow (w := w) e ⟨0, (w e).pos⟩ =
                    DLetter.arrow (w := w) f ⟨0, (w f).pos⟩) ↔ x = y :=
                  ⟨fun h ↦ by cases h; rfl, fun h ↦ by
                    have hb : b₁ = b₂ := congrArg Sigma.fst h
                    subst hb
                    have he : e = f := eq_of_heq (Sigma.mk.inj h).2
                    subst he; rfl⟩
                by_cases hxy' : x = y
                · have hb : b₁ = b₂ := congrArg Sigma.fst hxy'
                  subst hb
                  have hq : b₁ = (p.tail hnil).val.src := hqsrc
                  simp only [hxy, hxy', ↓reduceIte, evalNodPathLin_single, hq,
                    DPath.vertex_mul_eval]
                · simp only [mt hxy.mp hxy', hxy', ↓reduceIte, map_zero, zero_mul]
              · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
                simp only [r₀, Nat.not_le.mpr Nat.zero_lt_one, ↓reduceDIte, map_zero, zero_add]
                refine Finset.sum_congr rfl fun r hr ↦ ?_
                have hne0 : r.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
                have hge1 : 1 ≤ r.val := Nat.one_le_iff_ne_zero.mpr hne0
                simp only [hge1, ↓reduceDIte]
                rw [evalNodPathLin_prependProtectedLin, ih _ hlt _ _ rfl, DLetter.eval_ghost,
                  DLetter.eval_arrow, mul_assoc]
        · simp only [hforb, ↓reduceDIte, evalNodPathLin_single, NodPath.cons_val, DPath.eval_cons]
    · simp only [hmatch, ↓reduceDIte, map_zero]
      rw [← DLetter.eval_mul_vertex (k := k) l, ← DPath.vertex_mul_eval (k := k) p.val, mul_assoc,
        ← mul_assoc (WeightedLeavittPathAlgebra.vertex l.tgt),
        WeightedLeavittPathAlgebra.vertex_mul_vertex_of_ne hmatch, zero_mul, mul_zero]

private theorem evalNodPathLin_leftRegularRep {spec : ∀ u : V, IsRegularVertex u → Star u}
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    (x : WeightedLeavittPathAlgebra k V w) (m : NodPath V w spec →₀ k) :
    evalNodPathLin k spec (WeightedLeavittPathAlgebra.leftRegularRep k V w spec hspec x m) =
      x * evalNodPathLin k spec m := by
  let L₁ : WeightedLeavittPathAlgebra k V w →ₙₐ[k]
      Module.End k (NodPath V w spec →₀ k) :=
    WeightedLeavittPathAlgebra.leftRegularRep k V w spec hspec
  have hgen : ∀ y : WeightedLeavittPathAlgebra k V w,
      (∀ p : NodPath V w spec,
        evalNodPathLin k spec (L₁ y (Finsupp.single p 1)) = y * p.val.eval k) →
      ∀ m', evalNodPathLin k spec (L₁ y m') = y * evalNodPathLin k spec m' := by
    intro y hy m'
    induction m' using Finsupp.induction_linear with
    | zero => simp
    | add m₁ m₂ ih₁ ih₂ => simp [ih₁, ih₂, mul_add]
    | single p c =>
      have hc : Finsupp.single p c = c • Finsupp.single p (1 : k) := by simp
      rw [hc, map_smul, map_smul, map_smul, mul_smul_comm, hy p, evalNodPathLin_single]
  have hsub : ∀ a : WeightedFreeAlg k V w,
      ∀ m', evalNodPathLin k spec (L₁ (WeightedLeavittPathAlgebra.mk k V w a) m') =
        WeightedLeavittPathAlgebra.mk k V w a * evalNodPathLin k spec m' := by
    rintro ⟨f⟩
    induction f using Finsupp.induction_linear with
    | zero =>
      intro m'; change evalNodPathLin k spec (L₁ (WeightedLeavittPathAlgebra.mk k V w 0) m') =
        WeightedLeavittPathAlgebra.mk k V w 0 * _; simp
    | add f₁ f₂ ih₁ ih₂ =>
      intro m'
      have hadd : MonoidAlgebra.ofCoeff (f₁ + f₂) =
          MonoidAlgebra.ofCoeff f₁ + MonoidAlgebra.ofCoeff f₂ := rfl
      rw [hadd, map_add, map_add, LinearMap.add_apply, map_add, add_mul, ih₁, ih₂]
    | single word c =>
      intro m'
      have hsmul : MonoidAlgebra.ofCoeff (Finsupp.single word c) =
          c • MonoidAlgebra.single word (1 : k) := by
        rw [MonoidAlgebra.ofCoeff_single]; simp
      rw [hsmul, map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_mul_assoc]
      congr 1
      clear hsmul
      induction word using FreeSemigroup.recOnMul generalizing m' with
      | ih1 g =>
        refine hgen _ (fun p ↦ ?_) m'
        have hof : MonoidAlgebra.single (FreeSemigroup.of g) (1 : k) = WeightedFreeAlg.of g := rfl
        rw [hof]
        cases g with
        | vertex u =>
          rw [← WeightedLeavittPathAlgebra.vertex_def]
          rw [WeightedLeavittPathAlgebra.leftRegularRep_vertex]
          split_ifs with h
          · rw [evalNodPathLin_single, h, DPath.vertex_mul_eval]
          · rw [map_zero, DPath.vertex_mul_eval_of_ne h]
        | arrow e i =>
          rw [← WeightedLeavittPathAlgebra.arrow_def, ← DLetter.eval_arrow (k := k),
            WeightedLeavittPathAlgebra.leftRegularRep_letter, actLetterLin_single]
          exact evalNodPathLin_actLetterSingle hspec (.arrow e i) p
        | ghost e i =>
          rw [← WeightedLeavittPathAlgebra.ghost_def, ← DLetter.eval_ghost (k := k),
            WeightedLeavittPathAlgebra.leftRegularRep_letter, actLetterLin_single]
          exact evalNodPathLin_actLetterSingle hspec (.ghost e i) p
      | ih2 g word' ihg ihw =>
        have hmul : MonoidAlgebra.single (FreeSemigroup.of g * word') (1 : k) =
            MonoidAlgebra.single (FreeSemigroup.of g) 1 * MonoidAlgebra.single word' 1 := by
          simp [MonoidAlgebra.single_mul_single]
        rw [hmul, map_mul, map_mul, mul_apply_eq_comp, ihg, ihw, mul_assoc]
  obtain ⟨a, rfl⟩ := WeightedLeavittPathAlgebra.mk_surjective k V w x
  exact hsub a m

/-- **Hazrat–Preusser linear independence**: the evaluations `{p.val.eval k | p : NodPath V w spec}`
are linearly independent over `k`. -/
theorem linearIndependent_eval_nodPath (spec : ∀ u : V, IsRegularVertex u → Star u)
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u) :
    LinearIndependent k (fun p : NodPath V w spec ↦ p.val.eval k) := by
  classical
  rw [linearIndependent_iff]
  intro f hf
  ext p
  have hrep := congrArg (fun x ↦
    WeightedLeavittPathAlgebra.leftRegularRep k V w spec hspec x
      (Finsupp.single (NodPath.vertex p.val.tgt) 1) p) hf
  rw [map_zero, LinearMap.zero_apply, FunLike.coe_zero, Pi.zero_apply] at hrep
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply] at hrep
  rw [show (∑ d ∈ f.support,
      (WeightedLeavittPathAlgebra.leftRegularRep k V w spec hspec (f d • d.val.eval k))
        (Finsupp.single (NodPath.vertex p.val.tgt) 1)) p =
      ∑ d ∈ f.support,
        (WeightedLeavittPathAlgebra.leftRegularRep k V w spec hspec (f d • d.val.eval k))
          (Finsupp.single (NodPath.vertex p.val.tgt) 1) p from
    map_sum (FunLike.evalAddMonoidHom (NodPath V w spec →₀ k) p) _ _] at hrep
  have hterm : ∀ q ∈ f.support,
      (WeightedLeavittPathAlgebra.leftRegularRep k V w spec hspec (f q • q.val.eval k)
        (Finsupp.single (NodPath.vertex p.val.tgt) 1)) p =
      if q = p then f p else 0 := fun q _ ↦ by
    rw [map_smul, LinearMap.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases htgt : q.val.tgt = p.val.tgt
    · rw [← htgt, WeightedLeavittPathAlgebra.leftRegularRep_eval_single_vertex]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp]
    · rw [WeightedLeavittPathAlgebra.leftRegularRep_eval_single_vertex_of_ne spec hspec q htgt]
      have hqp : q ≠ p := fun h ↦ htgt (congrArg (fun r : NodPath V w spec ↦ r.val.tgt) h)
      simp [hqp]
  rw [Finset.sum_congr rfl hterm] at hrep
  by_cases hp : p ∈ f.support
  · rw [Finset.sum_ite_eq' f.support p] at hrep
    simpa [hp] using hrep
  · exact Finsupp.notMem_support_iff.mp hp

/-- **Hazrat–Preusser spanning**: the evaluations `{p.val.eval k | p : NodPath V w spec}` span
`WeightedLeavittPathAlgebra k V w` over `k`. -/
theorem span_eval_nodPath_eq_top (spec : ∀ u : V, IsRegularVertex u → Star u)
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u) :
    Submodule.span k (Set.range (fun p : NodPath V w spec ↦ p.val.eval k)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨F, _, hR⟩ := WeightedLeavittPathAlgebra.exists_finsetVertexSum_mul_eq x
  let mF : NodPath V w spec →₀ k := ∑ u ∈ F, Finsupp.single (NodPath.vertex u) 1
  have hmF : evalNodPathLin k spec mF = WeightedLeavittPathAlgebra.finsetVertexSum F := by
    rw [map_sum, WeightedLeavittPathAlgebra.finsetVertexSum_def]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [evalNodPathLin_single]
  have hx : evalNodPathLin k spec
      (WeightedLeavittPathAlgebra.leftRegularRep k V w spec hspec x mF) = x := by
    rw [evalNodPathLin_leftRegularRep hspec, hmF, hR]
  rw [← hx, evalNodPathLin, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun q _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)

end LeftRegularRep

namespace WeightedLeavittPathAlgebra

variable (k : Type w) [CommRing k] (V : Type u) [Quiver.{v} V] (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+)

/-- **Hazrat–Preusser Basis Theorem**: for any commutative ring `k`, arbitrary quiver `V`, weight
`w`, and valid special-edge selection `spec`, the evaluations of nod-paths form a `k`-basis of
`WeightedLeavittPathAlgebra k V w`. -/
noncomputable def nodPathBasis (spec : ∀ u : V, IsRegularVertex u → Star u)
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u) :
    Module.Basis (NodPath V w spec) k (WeightedLeavittPathAlgebra k V w) :=
  Module.Basis.mk (linearIndependent_eval_nodPath (k := k) spec hspec)
    (le_of_eq (span_eval_nodPath_eq_top (k := k) spec hspec).symm)

@[simp, grind =] theorem nodPathBasis_apply (spec : ∀ u : V, IsRegularVertex u → Star u)
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    (p : NodPath V w spec) : nodPathBasis k V w spec hspec p = p.val.eval k := by
  simp [nodPathBasis]

/-- Multiplication in `nodPathBasis` coordinates is given by the left-regular representation. -/
theorem nodPathBasis_repr_mul (spec : ∀ u : V, IsRegularVertex u → Star u)
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    (x y : WeightedLeavittPathAlgebra k V w) :
    (nodPathBasis k V w spec hspec).repr (x * y) =
      leftRegularRep k V w spec hspec x ((nodPathBasis k V w spec hspec).repr y) := by
  apply (nodPathBasis k V w spec hspec).repr.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  have hsymm : ∀ m : NodPath V w spec →₀ k,
      (nodPathBasis k V w spec hspec).repr.symm m = evalNodPathLin k spec m := fun m ↦ by
    rw [Module.Basis.repr_symm_apply, evalNodPathLin]
    have hfun : (⇑(nodPathBasis k V w spec hspec)) = fun p : NodPath V w spec ↦ p.val.eval k :=
      funext (nodPathBasis_apply k V w spec hspec)
    rw [hfun]
  rw [hsymm, evalNodPathLin_leftRegularRep hspec, ← hsymm, LinearEquiv.symm_apply_apply]

variable {k V w}

/-- Every vertex generator is nonzero in `WeightedLeavittPathAlgebra k V w` over a nontrivial
commutative ring `k`. -/
theorem vertex_ne_zero [Nontrivial k] (u : V) : vertex (k := k) (w := w) u ≠ 0 := by
  simpa using (nodPathBasis k V w (defaultSpecialEdge w) (defaultSpecialEdge_weight w)).ne_zero
    (NodPath.vertex u)

/-- `WeightedLeavittPathAlgebra k V w` is nontrivial whenever `k` is nontrivial and `V` is
nonempty. -/
instance instNontrivial [Nontrivial k] [Nonempty V] :
    Nontrivial (WeightedLeavittPathAlgebra k V w) :=
  ⟨⟨vertex (Classical.arbitrary V), 0, vertex_ne_zero _⟩⟩

end WeightedLeavittPathAlgebra

/-- Every nod-path evaluates to a nonzero element of `WeightedLeavittPathAlgebra k V w` over a
nontrivial commutative ring `k`. -/
theorem NodPath.eval_ne_zero {k : Type w} [CommRing k] [Nontrivial k] {V : Type u} [Quiver.{v} V]
    {w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+} {spec : ∀ u : V, IsRegularVertex u → Star u}
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    (p : NodPath V w spec) : p.val.eval k ≠ 0 := by
  simpa using (WeightedLeavittPathAlgebra.nodPathBasis k V w spec hspec).ne_zero p

end Quiver

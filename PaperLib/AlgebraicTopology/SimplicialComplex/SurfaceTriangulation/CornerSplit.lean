module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.SplitCore
public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.EdgeShrink

import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Models

/-!
# Corner Splitting on Closed Surface Triangulations

Closed-surface theorems for `AbstractSimplicialComplex.cornerSplit`: preservation of
`IsClosedSurfaceTriangulation`, Euler characteristic, combinatorial orientability, sphere and
real projective plane triangulations, contractibility (`IsCombinatorialCable`) of the newly
created edge `{none, some v}`, the canonical inverse simplicial equivalence
`edgeShrinkCornerSplitEquiv` (`sh ∘ sp ≃ id`), and non-vacuity / separation witnesses on `Fin 4`.

## Main declarations

- `AbstractSimplicialComplex.IsClosedSurfaceTriangulation.isClosedSurfaceTriangulation_cornerSplit`,
  `AbstractSimplicialComplex.IsClosedSurfaceTriangulation.eulerChar_cornerSplit`,
  `AbstractSimplicialComplex.isCombinatoriallyOrientable_cornerSplit_iff`,
  `AbstractSimplicialComplex.IsClosedSurfaceTriangulation.isCombinatorialCable_cornerSplit`.
- `IsProjectivePlaneTriangulation.isProjectivePlaneTriangulation_cornerSplit`,
  `IsSphereTriangulation.isSphereTriangulation_cornerSplit`.
- `AbstractSimplicialComplex.edgeShrinkCornerSplitEquiv`.
- `AbstractSimplicialComplex.exists_isCorner_and_not_fin_four`,
  `AbstractSimplicialComplex.exists_isLinkArc_and_not_fin_four`.
-/

public section

namespace AbstractSimplicialComplex

/-! ### 1. Private helpers for link adjacency and orientations under `splitComplex` -/

section CornerSplitHelpers

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

private lemma card_triple [DecidableEq ι] {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma natCard_option (hfin : Finite ι) : Nat.card (Option ι) = Nat.card ι + 1 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]

private lemma triple_comm12 [DecidableEq ι] (a b c : ι) :
    ({b, a, c} : Finset ι) = {a, b, c} := by ext x; simp [or_left_comm]

private lemma triple_comm23 [DecidableEq ι] (a b c : ι) :
    ({a, c, b} : Finset ι) = {a, b, c} := by ext x; simp [or_comm]

private lemma triple_comm312 [DecidableEq ι] (a b c : ι) :
    ({c, a, b} : Finset ι) = {a, b, c} := by ext x; simp; tauto

private lemma triple_comm231 [DecidableEq ι] (a b c : ι) :
    ({b, c, a} : Finset ι) = {a, b, c} := by ext x; simp; tauto

private lemma triple_comm321 [DecidableEq ι] (a b c : ι) :
    ({c, b, a} : Finset ι) = {a, b, c} := by ext x; simp; tauto

private def permSign [DecidableEq ι] (a b x y z : ι) : Bool :=
  let idx : ι → Fin 3 := fun t ↦ if t = a then 0 else if t = b then 1 else 2
  xor (xor (decide (idx y < idx x)) (decide (idx z < idx x))) (decide (idx z < idx y))

private lemma permSign_self [DecidableEq ι] {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    permSign a b a b c = false := by simp [permSign, hab.symm, hac.symm, hbc.symm]

private lemma permSign_swap12 [DecidableEq ι] {a b c x y z : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) (hz : z = a ∨ z = b ∨ z = c) :
    x ≠ y → permSign a b y x z = !permSign a b x y z := by
  intro hxy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> simp_all [permSign, hab.symm, hac.symm, hbc.symm]

private lemma permSign_swap23 [DecidableEq ι] {a b c x y z : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) (hz : z = a ∨ z = b ∨ z = c) :
    y ≠ z → permSign a b x z y = !permSign a b x y z := by
  intro hyz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> simp_all [permSign, hab.symm, hac.symm, hbc.symm]

private lemma splitComplex_other_link_adj [DecidableEq ι] {v x : ι}
    {E₁ : Set (Finset ι)} {S : Set ι} (hSv : ∀ t ∈ S, t ≠ v) (hvx : x ≠ v) (a b : Option ι) :
    ((splitComplex K v E₁ S).vertexLink (some x)).oneSkeleton.Adj a b ↔
      (∃ c d : ι,
        ((c = v ∧ ({x, d} : Finset ι) ∈ E₁ ∧ a = none) ∨
          ((c ≠ v ∨ ({x, d} : Finset ι) ∉ E₁) ∧ a = some c)) ∧
        ((d = v ∧ ({x, c} : Finset ι) ∈ E₁ ∧ b = none) ∨
          ((d ≠ v ∨ ({x, c} : Finset ι) ∉ E₁) ∧ b = some d)) ∧
        (K.vertexLink x).oneSkeleton.Adj c d) ∨
      (x ∈ S ∧ ((a = none ∧ b = some v) ∨ (a = some v ∧ b = none))) := by
  have hedge : ∀ p q : Option ι,
      ((splitComplex K v E₁ S).vertexLink (some x)).oneSkeleton.Adj p q ↔
        p ≠ q ∧ p ≠ some x ∧ q ≠ some x ∧
        ({some x, p, q} : Finset (Option ι)) ∈ splitComplex K v E₁ S := fun p q ↦ by
    rw [oneSkeleton_vertexLink_adj_iff]
    exact ⟨fun ⟨hpq, hpx, hqx, hm⟩ ↦ ⟨hpq, hpx.symm, hqx.symm, hm⟩,
      fun ⟨hpq, hpx, hqx, hm⟩ ↦ ⟨hpq, hpx.symm, hqx.symm, hm⟩⟩
  rw [hedge]
  constructor
  · rintro ⟨hab, hax, hbx, hm⟩
    rcases a with _ | a <;> rcases b with _ | b
    · exact (hab rfl).elim
    · by_cases hbv : b = v
      · subst b
        exact Or.inr ⟨(mem_splitComplex_none_v_t hvx).mp
          (triple_comm312 none (some v) (some x) ▸ hm), Or.inl ⟨rfl, rfl⟩⟩
      · have hm' : ({none, some x, some b} : Finset (Option ι)) ∈ splitComplex K v E₁ S :=
          triple_comm12 none (some x) (some b) ▸ hm
        obtain ⟨he1, hmem⟩ := (mem_splitComplex_none_xy (by simpa using hbx.symm)
          hvx.symm (Ne.symm hbv)).mp hm'
        exact Or.inl ⟨v, b, Or.inl ⟨rfl, he1, rfl⟩, Or.inr ⟨Or.inl hbv, rfl⟩,
          oneSkeleton_vertexLink_adj_iff.mpr ⟨Ne.symm hbv, hvx, by simpa using hbx.symm,
            triple_comm12 x v b ▸ hmem⟩⟩
    · by_cases hav : a = v
      · subst a
        exact Or.inr ⟨(mem_splitComplex_none_v_t hvx).mp
          (triple_comm321 none (some v) (some x) ▸ hm), Or.inr ⟨rfl, rfl⟩⟩
      · have hm' : ({none, some x, some a} : Finset (Option ι)) ∈ splitComplex K v E₁ S :=
          triple_comm231 none (some x) (some a) ▸ hm
        obtain ⟨he1, hmem⟩ := (mem_splitComplex_none_xy (by simpa using hax.symm)
          hvx.symm (Ne.symm hav)).mp hm'
        exact Or.inl ⟨a, v, Or.inr ⟨Or.inl hav, rfl⟩,
          Or.inl ⟨rfl, Finset.pair_comm x a ▸ he1, rfl⟩,
          oneSkeleton_vertexLink_adj_iff.mpr ⟨hav, by simpa using hax.symm, hvx,
            triple_comm312 x a v ▸ hmem⟩⟩
    · have hab' : a ≠ b := by simpa using hab
      have hxa : x ≠ a := by simpa [eq_comm] using hax
      have hxb : x ≠ b := by simpa [eq_comm] using hbx
      by_cases hav : a = v
      · subst a
        obtain ⟨he1, hmem⟩ := (mem_splitComplex_v_xy hxb hvx.symm hab').mp
          (triple_comm12 (some v) (some x) (some b) ▸ hm)
        exact Or.inl ⟨v, b, Or.inr ⟨Or.inr he1, rfl⟩, Or.inr ⟨Or.inl hab'.symm, rfl⟩,
          oneSkeleton_vertexLink_adj_iff.mpr ⟨hab', hvx, hxb, triple_comm12 x v b ▸ hmem⟩⟩
      · by_cases hbv : b = v
        · subst b
          obtain ⟨he1, hmem⟩ := (mem_splitComplex_v_xy hxa hvx.symm hab'.symm).mp
            (triple_comm231 (some v) (some x) (some a) ▸ hm)
          exact Or.inl ⟨a, v, Or.inr ⟨Or.inl hav, rfl⟩,
            Or.inr ⟨Or.inr (Finset.pair_comm x a ▸ he1), rfl⟩,
            oneSkeleton_vertexLink_adj_iff.mpr ⟨hab', hxa, hvx, triple_comm312 x a v ▸ hmem⟩⟩
        · have hm' := (mem_splitComplex_xyz hab' hxa.symm hxb.symm (Ne.symm hav) (Ne.symm hbv)
            hvx.symm).mp (triple_comm312 (some a) (some b) (some x) ▸ hm)
          exact Or.inl ⟨a, b, Or.inr ⟨Or.inl hav, rfl⟩, Or.inr ⟨Or.inl hbv, rfl⟩,
            oneSkeleton_vertexLink_adj_iff.mpr ⟨hab', hxa, hxb, triple_comm231 x a b ▸ hm'⟩⟩
  · rintro (⟨c, d, hc, hd, hcd⟩ | ⟨hxS, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · obtain ⟨hcdne, hxc, hxd, hmem⟩ := oneSkeleton_vertexLink_adj_iff.mp hcd
      rcases hc with ⟨hcv, he1, rfl⟩ | ⟨hc', rfl⟩ <;> rcases hd with ⟨hdv, he2, rfl⟩ | ⟨hd', rfl⟩
      · exact (hcdne (hcv.trans hdv.symm)).elim
      · subst c
        exact ⟨by simp, by simp, by simp [hxd.symm], triple_comm12 (some x) none (some d) ▸
          (mem_splitComplex_none_xy hxd hvx.symm hcdne).mpr ⟨he1, triple_comm12 v x d ▸ hmem⟩⟩
      · subst d
        exact ⟨by simp, by simp [hxc.symm], by simp,
          triple_comm312 (some x) (some c) none ▸
          (mem_splitComplex_none_xy hxc hvx.symm hcdne.symm).mpr
            ⟨Finset.pair_comm c x ▸ he2, triple_comm231 v x c ▸ hmem⟩⟩
      · refine ⟨by simp [hcdne], by simp [hxc.symm], by simp [hxd.symm], ?_⟩
        by_cases hcv : c = v
        · subst c
          exact triple_comm12 (some x) (some v) (some d) ▸
            (mem_splitComplex_v_xy hxd hvx.symm hcdne).mpr
              ⟨hc'.resolve_left (not_not.mpr rfl), triple_comm12 v x d ▸ hmem⟩
        · by_cases hdv : d = v
          · subst d
            exact triple_comm312 (some x) (some c) (some v) ▸
              (mem_splitComplex_v_xy hxc hvx.symm hcdne.symm).mpr
                ⟨hd'.resolve_left (not_not.mpr rfl), triple_comm231 v x c ▸ hmem⟩
          · exact triple_comm231 (some x) (some c) (some d) ▸
              (mem_splitComplex_xyz hcdne hxc.symm hxd.symm (Ne.symm hcv) (Ne.symm hdv)
                hvx.symm).mpr (triple_comm312 c d x ▸ hmem)
    · exact ⟨by simp, by simp, by simp [hvx.symm],
        triple_comm231 (some x) none (some v) ▸ (mem_splitComplex_none_v_t (hSv x hxS)).mpr hxS⟩
    · exact ⟨by simp, by simp [hvx.symm], by simp,
        triple_comm321 (some x) (some v) none ▸ (mem_splitComplex_none_v_t (hSv x hxS)).mpr hxS⟩

private lemma splitComplex_other_link_same [DecidableEq ι] {v x : ι} {E₁ : Set (Finset ι)}
    {S : Set ι} (hSv : ∀ t ∈ S, t ≠ v) (hvx : x ≠ v) (hxnot : x ∉ S)
    (hsame : ∀ y₁ y₂, (K.vertexLink x).oneSkeleton.Adj v y₁ →
      (K.vertexLink x).oneSkeleton.Adj v y₂ →
      (({x, y₁} : Finset ι) ∈ E₁ ↔ ({x, y₂} : Finset ι) ∈ E₁)) :
    ∃ φ : ι ↪ Option ι, ∀ a b : Option ι,
      ((splitComplex K v E₁ S).vertexLink (some x)).oneSkeleton.Adj a b ↔
        ∃ c d, φ c = a ∧ φ d = b ∧ (K.vertexLink x).oneSkeleton.Adj c d := by
  classical
  let z₀ : Option ι :=
    if ∃ y, (K.vertexLink x).oneSkeleton.Adj v y ∧ ({x, y} : Finset ι) ∈ E₁ then none else some v
  let φ : ι ↪ Option ι := ⟨fun c ↦ if c = v then z₀ else some c, fun c d hcd ↦ by
    by_cases hc : c = v <;> by_cases hd : d = v
    · exact hc.trans hd.symm
    · simp only [hc, hd, ↓reduceIte, z₀] at hcd; split_ifs at hcd; simp_all
    · simp only [hc, hd, ↓reduceIte, z₀] at hcd; split_ifs at hcd; simp_all
    · simp only [hc, hd, ↓reduceIte, Option.some.injEq] at hcd; exact hcd⟩
  refine ⟨φ, fun a b ↦ ?_⟩
  rw [splitComplex_other_link_adj hSv hvx]
  have hrel : ∀ {c d : ι} {p : Option ι}, (K.vertexLink x).oneSkeleton.Adj c d →
      (((c = v ∧ ({x, d} : Finset ι) ∈ E₁ ∧ p = none) ∨
        ((c ≠ v ∨ ({x, d} : Finset ι) ∉ E₁) ∧ p = some c)) ↔ φ c = p) := fun {c d p} hcd ↦ by
    by_cases hcv : c = v
    · subst c
      by_cases hxd : ({x, d} : Finset ι) ∈ E₁
      · have hz : z₀ = none := by
          simp only [z₀, ite_eq_left_iff]; exact fun h ↦ (h ⟨d, hcd, hxd⟩).elim
        simp [φ, hz, hxd, eq_comm]
      · have hz : z₀ = some v := by
          simp only [z₀, ite_eq_right_iff]
          rintro ⟨y, hvy, hy⟩; exact absurd ((hsame d y hcd hvy).mpr hy) hxd
        simp [φ, hz, hxd, eq_comm]
    · simp [φ, hcv, Ne.symm hcv, eq_comm]
  exact ⟨fun h ↦ h.elim (fun ⟨c, d, hc, hd, hcd⟩ ↦
      ⟨c, d, (hrel hcd).mp hc, (hrel hcd.symm).mp hd, hcd⟩) (fun ⟨hxS, _⟩ ↦ (hxnot hxS).elim),
    fun ⟨c, d, hc, hd, hcd⟩ ↦ Or.inl ⟨c, d, (hrel hcd).mpr hc, (hrel hcd.symm).mpr hd, hcd⟩⟩

private lemma splitComplex_other_link_split_adj [DecidableEq ι] {v x yA yB : ι}
    {E₁ : Set (Finset ι)} {S : Set ι} (hSv : ∀ t ∈ S, t ≠ v) (hvx : x ≠ v) (hxS : x ∈ S)
    (hneAB : yA ≠ yB) (hnbAB : {w | (K.vertexLink x).oneSkeleton.Adj v w} = {yA, yB})
    (heA : ({x, yA} : Finset ι) ∈ E₁) (heB : ({x, yB} : Finset ι) ∉ E₁) (p q : Option ι) :
    ((splitComplex K v E₁ S).vertexLink (some x)).oneSkeleton.Adj p q ↔
      ((embL (K.vertexLink x)).oneSkeleton.Adj p q ∧
        ¬ ((p = some v ∧ q = some yA) ∨ (p = some yA ∧ q = some v))) ∨
      (p = none ∧ (q = some v ∨ q = some yA)) ∨ (q = none ∧ (p = some v ∨ p = some yA)) := by
  let Lx := K.vertexLink x
  have hvyA : Lx.oneSkeleton.Adj v yA :=
    show yA ∈ {w | Lx.oneSkeleton.Adj v w} from hnbAB ▸ Set.mem_insert yA {yB}
  have hvyB : Lx.oneSkeleton.Adj v yB :=
    show yB ∈ {w | Lx.oneSkeleton.Adj v w} from
      hnbAB ▸ Set.mem_insert_of_mem yA (Set.mem_singleton yB)
  have huniq : ∀ d, Lx.oneSkeleton.Adj v d → ({x, d} : Finset ι) ∈ E₁ → d = yA := fun d hd he ↦
    (hnbAB ▸ hd : d ∈ ({yA, yB} : Set ι)).resolve_right fun h ↦
      heB (Set.mem_singleton_iff.mp h ▸ he)
  rw [splitComplex_other_link_adj hSv hvx]
  constructor
  · rintro (⟨c, d, hc, hd, hcd⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rcases hc with ⟨rfl, hde, rfl⟩ | ⟨hc', rfl⟩ <;> rcases hd with ⟨rfl, hce, rfl⟩ | ⟨hd', rfl⟩
      · exact (hcd.ne rfl).elim
      · rcases huniq d hcd hde with rfl; exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · rcases huniq c hcd.symm (Finset.pair_comm c x ▸ hce) with rfl
        exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
      · refine Or.inl ⟨(embL_adj Lx _ _).mpr ⟨c, d, rfl, rfl, hcd⟩, ?_⟩
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hcv : c = v := Option.some_injective _ h1
          have hdy : d = yA := Option.some_injective _ h2
          subst c; subst d; exact hc'.elim (· rfl) (· heA)
        · have hcy : c = yA := Option.some_injective _ h1
          have hdv : d = v := Option.some_injective _ h2
          subst c; subst d; exact hd'.elim (· rfl) (· (Finset.pair_comm yA x ▸ heA))
    · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
  · rintro (⟨h, hnot⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · obtain ⟨c, d, rfl, rfl, hcd⟩ := (embL_adj Lx p q).mp h
      by_cases hcv : c = v
      · subst c
        have hdyB : d = yB := Set.mem_singleton_iff.mp
          ((hnbAB ▸ hcd : d ∈ ({yA, yB} : Set ι)).resolve_left fun hd ↦
            hnot (Or.inl ⟨rfl, hd ▸ rfl⟩))
        subst d
        exact Or.inl ⟨v, yB, Or.inr ⟨Or.inr heB, rfl⟩, Or.inr ⟨Or.inl hvyB.ne.symm, rfl⟩, hcd⟩
      · by_cases hdv : d = v
        · subst d
          have hcyB : c = yB := Set.mem_singleton_iff.mp
            ((hnbAB ▸ hcd.symm : c ∈ ({yA, yB} : Set ι)).resolve_left fun hc ↦
              hnot (Or.inr ⟨hc ▸ rfl, rfl⟩))
          subst c
          exact Or.inl ⟨yB, v, Or.inr ⟨Or.inl hvyB.ne.symm, rfl⟩,
            Or.inr ⟨Or.inr (Finset.pair_comm yB x ▸ heB), rfl⟩, hcd⟩
        · exact Or.inl ⟨c, d, Or.inr ⟨Or.inl hcv, rfl⟩, Or.inr ⟨Or.inl hdv, rfl⟩, hcd⟩
    · exact Or.inr ⟨hxS, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨v, yA, Or.inl ⟨rfl, heA, rfl⟩, Or.inr ⟨Or.inl hvyA.ne.symm, rfl⟩, hvyA⟩
    · exact Or.inr ⟨hxS, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨yA, v, Or.inr ⟨Or.inl hvyA.ne.symm, rfl⟩,
        Or.inl ⟨rfl, Finset.pair_comm yA x ▸ heA, rfl⟩, hvyA.symm⟩

private lemma linkArc_unpack [DecidableEq ι] {L : PreAbstractSimplicialComplex ι} {u w : ι}
    {E₁ : Set (Finset ι)} (harc : IsLinkArc L u w E₁) :
    ∃ L₁ L₂ : PreAbstractSimplicialComplex ι,
      L₁.IsLinkPath ∧ L₂.IsLinkPath ∧
      L₁.vertices ∩ L₂.vertices = {u, w} ∧ E₁ = {e ∈ L₁.faces | e.card = 2} ∧
      {x ∈ L₁.vertices | ({y : ι | L₁.oneSkeleton.Adj x y}).ncard = 1} = {u, w} ∧
      {x ∈ L₂.vertices | ({y : ι | L₂.oneSkeleton.Adj x y}).ncard = 1} = {u, w} ∧
      (∀ x y, L.oneSkeleton.Adj x y ↔ L₁.oneSkeleton.Adj x y ∨ L₂.oneSkeleton.Adj x y) ∧
      (∀ x y, ({x, y} : Finset ι) ∈ E₁ ∧ L.oneSkeleton.Adj x y ↔ L₁.oneSkeleton.Adj x y) ∧
      (∀ x y, ({x, y} : Finset ι) ∉ E₁ ∧ L.oneSkeleton.Adj x y ↔ L₂.oneSkeleton.Adj x y) ∧
      (∀ x, x ∈ L.vertices ↔ x ∈ L₁.vertices ∨ x ∈ L₂.vertices) := by
  obtain ⟨hcyc, _, L₁, L₂, hP₁, hP₂, hend₁, hend₂, hinter, hE₁, hunion, hdisj⟩ :=
    isLinkArc_iff.mp harc
  have hpureL := (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hcyc).2.1
  have hpure₁ := (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP₁).2.1
  have hpure₂ := (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP₂).2.1
  have hadj : ∀ x y, L.oneSkeleton.Adj x y ↔ L₁.oneSkeleton.Adj x y ∨ L₂.oneSkeleton.Adj x y := by
    intro x y; rw [PreAbstractSimplicialComplex.oneSkeleton_adj,
      PreAbstractSimplicialComplex.oneSkeleton_adj, PreAbstractSimplicialComplex.oneSkeleton_adj]
    refine ⟨fun ⟨hne, hm⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨hne, hm⟩ ↦ ⟨hne, ?_⟩)
        (fun ⟨hne, hm⟩ ↦ ⟨hne, ?_⟩)⟩
    · have h2 : ({x, y} : Finset ι) ∈ {e ∈ L.faces | e.card = 2} := ⟨hm, Finset.card_pair hne⟩
      rcases hunion ▸ h2 with h1 | h2'
      · exact Or.inl ⟨hne, h1.1⟩
      · exact Or.inr ⟨hne, h2'.1⟩
    · exact ((hunion.symm ▸ Set.mem_union_left _ (⟨hm, Finset.card_pair hne⟩ :
        ({x, y} : Finset ι) ∈ {e ∈ L₁.faces | e.card = 2}) :
        ({x, y} : Finset ι) ∈ {e ∈ L.faces | e.card = 2})).1
    · exact ((hunion.symm ▸ Set.mem_union_right _ (⟨hm, Finset.card_pair hne⟩ :
        ({x, y} : Finset ι) ∈ {e ∈ L₂.faces | e.card = 2}) :
        ({x, y} : Finset ι) ∈ {e ∈ L.faces | e.card = 2})).1
  have h1 : ∀ x y, ({x, y} : Finset ι) ∈ E₁ ∧ L.oneSkeleton.Adj x y ↔ L₁.oneSkeleton.Adj x y := by
    intro x y; refine ⟨fun ⟨he, ha⟩ ↦ ?_, fun ha ↦ ?_⟩
    · obtain ⟨hne, _⟩ := PreAbstractSimplicialComplex.oneSkeleton_adj.mp ha
      exact PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hne, (hE₁ ▸ he).1⟩
    · obtain ⟨hne, hm⟩ := PreAbstractSimplicialComplex.oneSkeleton_adj.mp ha
      exact ⟨hE₁.symm ▸ ⟨hm, Finset.card_pair hne⟩, (hadj x y).mpr (Or.inl ha)⟩
  have h2 : ∀ x y, ({x, y} : Finset ι) ∉ E₁ ∧ L.oneSkeleton.Adj x y ↔ L₂.oneSkeleton.Adj x y := by
    intro x y; refine ⟨fun ⟨he, ha⟩ ↦ ?_, fun ha ↦ ?_⟩
    · exact ((hadj x y).mp ha).resolve_left fun ha1 ↦ he ((h1 x y).mpr ha1).1
    · obtain ⟨hne, hm⟩ := PreAbstractSimplicialComplex.oneSkeleton_adj.mp ha
      have hne1 : ({x, y} : Finset ι) ∉ E₁ := fun he1 ↦
        (Set.disjoint_left.mp hdisj (hE₁ ▸ he1)) ⟨hm, Finset.card_pair hne⟩
      exact ⟨hne1, (hadj x y).mpr (Or.inr ha)⟩
  have hV : ∀ x, x ∈ L.vertices ↔ x ∈ L₁.vertices ∨ x ∈ L₂.vertices := fun x ↦ by
    rw [mem_vertices_iff_exists_adj hpureL, mem_vertices_iff_exists_adj hpure₁,
      mem_vertices_iff_exists_adj hpure₂]
    simp_rw [hadj]; exact ⟨fun ⟨y, h⟩ ↦ h.elim (fun h ↦ Or.inl ⟨y, h⟩) (fun h ↦ Or.inr ⟨y, h⟩),
      fun h ↦ h.elim (fun ⟨y, h⟩ ↦ ⟨y, Or.inl h⟩) (fun ⟨y, h⟩ ↦ ⟨y, Or.inr h⟩)⟩
  exact ⟨L₁, L₂, hP₁, hP₂, hinter, hE₁, hend₁, hend₂, hadj, h1, h2, hV⟩

private lemma splitComplex_none_link_adj [DecidableEq ι] {v : ι} {E₁ : Set (Finset ι)} {S : Set ι}
    (hSv : ∀ t ∈ S, t ≠ v) (x y : Option ι) :
    ((splitComplex K v E₁ S).vertexLink none).oneSkeleton.Adj x y ↔
      (∃ a b, some a = x ∧ some b = y ∧ ({a, b} : Finset ι) ∈ E₁ ∧
        (K.vertexLink v).oneSkeleton.Adj a b) ∨
      (x = some v ∧ ∃ t ∈ S, y = some t) ∨ (y = some v ∧ ∃ t ∈ S, x = some t) := by
  rw [oneSkeleton_vertexLink_adj_iff]
  constructor
  · rintro ⟨hxy, hnx, hny, hm⟩
    rcases x with _ | a; · exact (hnx rfl).elim
    rcases y with _ | b; · exact (hny rfl).elim
    by_cases hav : a = v
    · subst a
      exact Or.inr (Or.inl ⟨rfl, b,
        (mem_splitComplex_none_v_t (by simpa using hxy.symm)).mp hm, rfl⟩)
    · by_cases hbv : b = v
      · subst b
        exact Or.inr (Or.inr ⟨rfl, a, (mem_splitComplex_none_v_t (by simpa using hxy)).mp
          (triple_comm23 none (some a) (some v) ▸ hm), rfl⟩)
      · obtain ⟨he1, hmem⟩ := (mem_splitComplex_none_xy (by simpa using hxy) (Ne.symm hav)
          (Ne.symm hbv)).mp hm
        exact Or.inl ⟨a, b, rfl, rfl, he1,
          oneSkeleton_vertexLink_adj_iff.mpr ⟨by simpa using hxy, Ne.symm hav, Ne.symm hbv, hmem⟩⟩
  · rintro (⟨a, b, rfl, rfl, he1, hlk⟩ | ⟨rfl, t, ht, rfl⟩ | ⟨rfl, t, ht, rfl⟩)
    · obtain ⟨hab, hva, hvb, hmem⟩ := oneSkeleton_vertexLink_adj_iff.mp hlk
      exact ⟨by simp [hab], by simp, by simp,
        (mem_splitComplex_none_xy hab hva hvb).mpr ⟨he1, hmem⟩⟩
    · exact ⟨by simp [(hSv t ht).symm], by simp, by simp,
        (mem_splitComplex_none_v_t (hSv t ht)).mpr ht⟩
    · exact ⟨by simp [hSv t ht], by simp, by simp,
        triple_comm23 none (some v) (some t) ▸ (mem_splitComplex_none_v_t (hSv t ht)).mpr ht⟩

private lemma splitComplex_v_link_adj [DecidableEq ι] {v : ι} {E₁ : Set (Finset ι)} {S : Set ι}
    (hSv : ∀ t ∈ S, t ≠ v) (x y : Option ι) :
    ((splitComplex K v E₁ S).vertexLink (some v)).oneSkeleton.Adj x y ↔
      (∃ a b, some a = x ∧ some b = y ∧ ({a, b} : Finset ι) ∉ E₁ ∧
        (K.vertexLink v).oneSkeleton.Adj a b) ∨
      (x = none ∧ ∃ t ∈ S, y = some t) ∨ (y = none ∧ ∃ t ∈ S, x = some t) := by
  rw [oneSkeleton_vertexLink_adj_iff]
  constructor
  · rintro ⟨hxy, hnx, hny, hm⟩
    rcases x with _ | a
    · rcases y with _ | b; · exact (hxy rfl).elim
      exact Or.inr (Or.inl ⟨rfl, b, (mem_splitComplex_none_v_t (by simpa [eq_comm] using hny)).mp
        (triple_comm12 none (some v) (some b) ▸ hm), rfl⟩)
    · rcases y with _ | b
      · exact Or.inr (Or.inr ⟨rfl, a, (mem_splitComplex_none_v_t (by simpa [eq_comm] using hnx)).mp
          (triple_comm231 none (some v) (some a) ▸ hm), rfl⟩)
      · have hav : v ≠ a := by simpa [eq_comm] using hnx
        have hbv : v ≠ b := by simpa [eq_comm] using hny
        obtain ⟨he1, hmem⟩ := (mem_splitComplex_v_xy (by simpa using hxy) hav hbv).mp hm
        exact Or.inl ⟨a, b, rfl, rfl, he1,
          oneSkeleton_vertexLink_adj_iff.mpr ⟨by simpa using hxy, hav, hbv, hmem⟩⟩
  · rintro (⟨a, b, rfl, rfl, he1, hlk⟩ | ⟨rfl, t, ht, rfl⟩ | ⟨rfl, t, ht, rfl⟩)
    · obtain ⟨hab, hva, hvb, hmem⟩ := oneSkeleton_vertexLink_adj_iff.mp hlk
      exact ⟨by simp [hab], by simp [hva], by simp [hvb],
        (mem_splitComplex_v_xy hab hva hvb).mpr ⟨he1, hmem⟩⟩
    · exact ⟨by simp, by simp, by simp [(hSv t ht).symm],
        triple_comm12 (some v) none (some t) ▸ (mem_splitComplex_none_v_t (hSv t ht)).mpr ht⟩
    · exact ⟨by simp, by simp [(hSv t ht).symm], by simp,
        triple_comm312 (some v) (some t) none ▸ (mem_splitComplex_none_v_t (hSv t ht)).mpr ht⟩

private lemma splitComplex_orientable_mpr [DecidableEq ι] {v : ι} {E₁ : Set (Finset ι)}
    {S : Set ι} (hSv : ∀ t ∈ S, t ≠ v) (hK : K.IsCombinatoriallyOrientable)
    (htri_val : ∀ o : ι → ι → ι → Bool,
      (∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → ({a, b, c} : Finset ι) ∈ K →
        o b a c = !o a b c ∧ o a c b = !o a b c) →
      (∀ a b c d : ι, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
        ({a, b, c} : Finset ι) ∈ K → ({a, b, d} : Finset ι) ∈ K → o a b c ≠ o a b d) →
      ∃ val : ι → Bool,
        (∀ t ∈ S, ∀ x, x ≠ v → x ≠ t → ({v, t, x} : Finset ι) ∈ K → ({t, x} : Finset ι) ∈ E₁ →
          val t = o v t x) ∧
        (∀ t ∈ S, ∀ x, x ≠ v → x ≠ t → ({v, t, x} : Finset ι) ∈ K → ({t, x} : Finset ι) ∉ E₁ →
          val t = !o v t x) ∧
        (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → val t₁ ≠ val t₂)) :
    (splitComplex K v E₁ S).IsCombinatoriallyOrientable := by
  classical
  obtain ⟨o, halt, hcompat⟩ := isCombinatoriallyOrientable_iff_finset.mp hK
  obtain ⟨val, hval1, hval2, hval_ne⟩ := htri_val o halt hcompat
  let π : Option ι → ι := Option.elim' v id
  let o' : Option ι → Option ι → Option ι → Bool := fun a b c ↦
    if none ∈ ({a, b, c} : Finset (Option ι)) ∧ some v ∈ ({a, b, c} : Finset (Option ι)) then
      let t : ι :=
        if a ≠ none ∧ a ≠ some v then π a else if b ≠ none ∧ b ≠ some v then π b else π c
      xor (val t) (permSign none (some v) a b c)
    else o (π a) (π b) (π c)
  have hmem_t : ∀ {p q r : Option ι} {t : ι},
      ({p, q, r} : Finset (Option ι)) = {none, some v, some t} →
      ∀ z ∈ ({p, q, r} : Finset (Option ι)), z = none ∨ z = some v ∨ z = some t :=
    fun {p q r t} heq z hz ↦ by
      have hz' : z ∈ ({none, some v, some t} : Finset (Option ι)) := heq ▸ hz
      simpa using hz'
  have hnew_t : ∀ {a b c : Option ι} {t : ι}, a ≠ b → b ≠ c → a ≠ c →
      ({a, b, c} : Finset (Option ι)) = {none, some v, some t} → t ≠ v →
      (none ∈ ({a, b, c} : Finset (Option ι)) ∧ some v ∈ ({a, b, c} : Finset (Option ι))) ∧
      (if a ≠ none ∧ a ≠ some v then π a else if b ≠ none ∧ b ≠ some v then π b else π c) = t ∧
      (a = none ∨ a = some v ∨ a = some t) ∧ (b = none ∨ b = some v ∨ b = some t) ∧
      (c = none ∨ c = some v ∨ c = some t) := fun {a b c t} hab hbc hac heq htv ↦ by
    have ha := hmem_t heq a (by simp)
    have hb := hmem_t heq b (by simp)
    have hc := hmem_t heq c (by simp)
    refine ⟨⟨heq ▸ by simp, heq ▸ by simp⟩, ?_, ha, hb, hc⟩
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | exact (hbc rfl).elim | exact (hac rfl).elim | simp [π, htv]
  have hnot_both : ∀ {a b c : Option ι}, a ≠ b → b ≠ c → a ≠ c →
      ({a, b, c} : Finset (Option ι)) ∈ splitComplex K v E₁ S →
      ¬ (none ∈ ({a, b, c} : Finset (Option ι)) ∧ some v ∈ ({a, b, c} : Finset (Option ι))) →
      π a ≠ π b ∧ π b ≠ π c ∧ π a ≠ π c ∧ ({π a, π b, π c} : Finset ι) ∈ K := by
    intro a b c hab hbc hac hm hnb
    have hπ_inj : ∀ x y : Option ι, x ∈ ({a, b, c} : Finset (Option ι)) →
        y ∈ ({a, b, c} : Finset (Option ι)) → π x = π y → x = y := fun x y hx hy heq ↦ by
      rcases x with _ | x <;> rcases y with _ | y
      · rfl
      · have : y = v := heq.symm; subst y; exact (hnb ⟨hx, hy⟩).elim
      · have : x = v := heq; subst x; exact (hnb ⟨hy, hx⟩).elim
      · exact congrArg some heq
    have h1 : π a ≠ π b := fun h ↦ hab (hπ_inj a b (by simp) (by simp) h)
    have h2 : π b ≠ π c := fun h ↦ hbc (hπ_inj b c (by simp) (by simp) h)
    have h3 : π a ≠ π c := fun h ↦ hac (hπ_inj a c (by simp) (by simp) h)
    refine ⟨h1, h2, h3, ?_⟩
    rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c
    · exact (hab rfl).elim
    · exact (hab rfl).elim
    · exact (hac rfl).elim
    · exact ((mem_splitComplex_none_xy h2 h1 h3).mp hm).2
    · exact (hbc rfl).elim
    · exact triple_comm12 a v c ▸ ((mem_splitComplex_none_xy h3 h1.symm h2).mp
        (triple_comm12 none (some a) (some c) ▸ hm)).2
    · exact triple_comm312 a b v ▸ ((mem_splitComplex_none_xy h1 h3.symm h2.symm).mp
        (triple_comm231 none (some a) (some b) ▸ hm)).2
    · by_cases hav : a = v
      · subst a; exact ((mem_splitComplex_v_xy h2 h1 h3).mp hm).2
      · by_cases hbv : b = v
        · subst b
          exact triple_comm12 a v c ▸ ((mem_splitComplex_v_xy h3 h1.symm h2).mp
            (triple_comm12 (some v) (some a) (some c) ▸ hm)).2
        · by_cases hcv : c = v
          · subst c
            exact triple_comm312 a b v ▸ ((mem_splitComplex_v_xy h1 h3.symm h2.symm).mp
              (triple_comm231 (some v) (some a) (some b) ▸ hm)).2
          · exact (mem_splitComplex_xyz h1 h3 h2 (Ne.symm hav) (Ne.symm hbv) (Ne.symm hcv)).mp hm
  have hclass : ∀ {a b c : Option ι}, a ≠ b → b ≠ c → a ≠ c →
      ({a, b, c} : Finset (Option ι)) ∈ splitComplex K v E₁ S →
      (∃ t ∈ S, ({a, b, c} : Finset (Option ι)) = {none, some v, some t}) ∨
      ¬ (none ∈ ({a, b, c} : Finset (Option ι)) ∧ some v ∈ ({a, b, c} : Finset (Option ι))) := by
    intro a b c hab hbc hac hm
    by_cases hboth :
        none ∈ ({a, b, c} : Finset (Option ι)) ∧ some v ∈ ({a, b, c} : Finset (Option ι))
    · left
      have hrem : (({a, b, c} : Finset (Option ι)) \ {none, some v}).card = 1 := by
        rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, hboth.1, hboth.2]),
          card_triple hab hac hbc, Finset.card_pair (by simp)]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrem
      obtain ⟨hz_in, hz_not⟩ := Finset.mem_sdiff.mp (hz.symm ▸ Finset.mem_singleton_self z)
      rcases z with _ | t
      · exact (hz_not (by simp)).elim
      · have htv : t ≠ v := fun h ↦ hz_not (by simp [h])
        have heq : ({a, b, c} : Finset (Option ι)) = {none, some v, some t} :=
          (Finset.eq_of_subset_of_card_le
            (by simp [Finset.insert_subset_iff, hboth.1, hboth.2, hz_in])
            (by rw [card_triple hab hac hbc,
              card_triple (by simp) (by simp) (by simp [htv.symm])])).symm
        exact ⟨t, (mem_splitComplex_none_v_t htv).mp (heq ▸ hm), heq⟩
    · exact Or.inr hboth
  have halt' : ∀ a b c : Option ι, a ≠ b → b ≠ c → a ≠ c →
      ({a, b, c} : Finset (Option ι)) ∈ splitComplex K v E₁ S →
      o' b a c = !o' a b c ∧ o' a c b = !o' a b c := fun a b c hab hbc hac hm ↦ by
    rcases hclass hab hbc hac hm with ⟨t, htS, heq⟩ | hnb
    · have htv := hSv t htS
      obtain ⟨hb, ht, ha', hb', hc'⟩ := hnew_t hab hbc hac heq htv
      obtain ⟨hb1, ht1, _, _, _⟩ := hnew_t hab.symm hac hbc ((triple_comm12 a b c).trans heq) htv
      obtain ⟨hb2, ht2, _, _, _⟩ := hnew_t hac hbc.symm hab ((triple_comm23 a b c).trans heq) htv
      simp only [o', hb, hb1, hb2, ht, ht1, ht2, and_self, ↓reduceIte]
      rw [permSign_swap12 (by simp) (by simp) (by simp [htv.symm]) ha' hb' hc' hab,
        permSign_swap23 (by simp) (by simp) (by simp [htv.symm]) ha' hb' hc' hbc]
      cases val t <;> cases permSign none (some v) a b c <;> simp
    · obtain ⟨h1, h2, h3, hmK⟩ := hnot_both hab hbc hac hm hnb
      have hnb1 : ¬ (none ∈ ({b, a, c} : Finset (Option ι)) ∧
          some v ∈ ({b, a, c} : Finset (Option ι))) := by rwa [triple_comm12]
      have hnb2 : ¬ (none ∈ ({a, c, b} : Finset (Option ι)) ∧
          some v ∈ ({a, c, b} : Finset (Option ι))) := by rwa [triple_comm23]
      simp only [o', hnb, hnb1, hnb2, ↓reduceIte]
      exact halt (π a) (π b) (π c) h1 h2 h3 hmK
  refine isCombinatoriallyOrientable_iff_finset.mpr
    ⟨o', halt', fun a b c d hab hac hbc had hbd hcd h1 h2 ↦ ?_⟩
  have heval_new : ∀ {t : ι}, t ≠ v → o' none (some v) (some t) = val t := fun {t} htv ↦ by
    obtain ⟨hb, ht, _, _, _⟩ := hnew_t (a := none) (b := some v) (c := some t)
      (by simp) (by simp [htv.symm]) (by simp) rfl htv
    have hps : permSign none (some v) none (some v) (some t) = false :=
      permSign_self (by simp) (by simp) (by simp [htv.symm])
    simp only [o', hb, ht, hps, and_self, ↓reduceIte, Bool.xor_false]
  have hmixed : ∀ {t : ι} {p q r s : Option ι}, t ∈ S →
      p ≠ q → p ≠ r → q ≠ r → p ≠ s → q ≠ s → r ≠ s →
      ({p, q, r} : Finset (Option ι)) = {none, some v, some t} →
      ({p, q, s} : Finset (Option ι)) ∈ splitComplex K v E₁ S →
      ¬ (none ∈ ({p, q, s} : Finset (Option ι)) ∧ some v ∈ ({p, q, s} : Finset (Option ι))) →
      o' p q r ≠ o' p q s := by
    intro t p q r s ht hpq hpr hqr hps hqs hrs heqp hms hnbs
    have htv := hSv t ht
    have hmt := (mem_splitComplex_none_v_t (K := K) (E₁ := E₁) htv).mpr ht
    have hcase : ((p = none ∧ q = some t ∧ r = some v) ∨ (p = some v ∧ q = some t ∧ r = none) ∨
        (p = some t ∧ q = none ∧ r = some v) ∨ (p = some t ∧ q = some v ∧ r = none)) ∧
        ∃ x, s = some x ∧ x ≠ v ∧ x ≠ t := by
      have hp := hmem_t heqp p (by simp)
      have hq := hmem_t heqp q (by simp)
      have hr := hmem_t heqp r (by simp)
      have hps_not : ¬ (p = none ∧ q = some v) ∧ ¬ (p = some v ∧ q = none) :=
        ⟨fun ⟨h1, h2⟩ ↦ hnbs ⟨h1 ▸ by simp, h2 ▸ by simp⟩,
         fun ⟨h1, h2⟩ ↦ hnbs ⟨h2 ▸ by simp, h1 ▸ by simp⟩⟩
      have h4 : (p = none ∧ q = some t ∧ r = some v) ∨ (p = some v ∧ q = some t ∧ r = none) ∨
          (p = some t ∧ q = none ∧ r = some v) ∨ (p = some t ∧ q = some v ∧ r = none) := by
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
          rcases hr with rfl | rfl | rfl <;>
          first | exact (hpq rfl).elim | exact (hpr rfl).elim | exact (hqr rfl).elim |
            exact (hps_not.1 ⟨rfl, rfl⟩).elim | exact (hps_not.2 ⟨rfl, rfl⟩).elim |
            exact Or.inl ⟨rfl, rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩) |
            exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) |
            exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      refine ⟨h4, ?_⟩
      rcases s with _ | x
      · rcases h4 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact (hps rfl).elim
        · exact (hnbs ⟨by simp, by simp⟩).elim
        · exact (hqs rfl).elim
        · exact (hnbs ⟨by simp, by simp⟩).elim
      · refine ⟨x, rfl, fun hxv ↦ ?_, fun hxt ↦ ?_⟩
        · subst hxv
          rcases h4 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
          · exact hnbs ⟨by simp, by simp⟩
          · exact hps rfl
          · exact hnbs ⟨by simp, by simp⟩
          · exact hqs rfl
        · subst hxt
          rcases h4 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
            first | exact hps rfl | exact hqs rfl
    obtain ⟨h4, x, rfl, hxv, hxt⟩ := hcase
    have hfl1 := (halt' none (some v) (some t) (by simp) (by simp [htv.symm]) (by simp) hmt).1
    have hfl2 := (halt' none (some v) (some t) (by simp) (by simp [htv.symm]) (by simp) hmt).2
    have ho_eq : o' p q (some x) = o (π p) (π q) x := by simp only [o', hnbs, ↓reduceIte, π]; rfl
    rcases h4 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨he1, hmem⟩ := (mem_splitComplex_none_xy hxt.symm htv.symm hxv.symm).mp hms
      simp only [π, Option.elim'_none, Option.elim'_some, id] at ho_eq
      rw [hfl2, heval_new htv, ho_eq, hval1 t ht x hxv hxt hmem he1]; cases o v t x <;> simp
    · obtain ⟨he2, hmem⟩ := (mem_splitComplex_v_xy hxt.symm htv.symm hxv.symm).mp hms
      simp only [π, Option.elim'_some, id] at ho_eq
      have h2a := (halt' (some v) none (some t) (by simp) (by simp) (by simp [htv.symm])
        (triple_comm12 (some v) none (some t) ▸ hmt)).2
      rw [h2a, hfl1, heval_new htv, ho_eq, hval2 t ht x hxv hxt hmem he2]
      cases o v t x <;> simp
    · obtain ⟨he1, hmem⟩ := (mem_splitComplex_none_xy hxt.symm htv.symm hxv.symm).mp
        (triple_comm12 none (some t) (some x) ▸ hms)
      simp only [π, Option.elim'_none, Option.elim'_some, id] at ho_eq
      have h2a := (halt' none (some t) (some v) (by simp) (by simp [htv]) (by simp)
        (triple_comm23 none (some t) (some v) ▸ hmt)).1
      rw [h2a, hfl2, heval_new htv, ho_eq,
        (halt v t x htv.symm hxt.symm hxv.symm hmem).1, hval1 t ht x hxv hxt hmem he1]
      cases o v t x <;> simp
    · obtain ⟨he2, hmem⟩ := (mem_splitComplex_v_xy hxt.symm htv.symm hxv.symm).mp
        (triple_comm12 (some v) (some t) (some x) ▸ hms)
      simp only [π, Option.elim'_some, id] at ho_eq
      have h2a := (halt' (some v) none (some t) (by simp) (by simp) (by simp [htv.symm])
        (triple_comm12 (some v) none (some t) ▸ hmt)).2
      have h3a := (halt' (some v) (some t) none (by simp [htv.symm]) (by simp) (by simp)
        (triple_comm312 (some v) (some t) none ▸ hmt)).1
      rw [h3a, h2a, hfl1, heval_new htv, ho_eq,
        (halt v t x htv.symm hxt.symm hxv.symm hmem).1, hval2 t ht x hxv hxt hmem he2]
      cases o v t x <;> simp
  rcases hclass hab hbc hac h1 with ⟨t₁, ht₁, heq1⟩ | hnb1 <;>
    rcases hclass hab hbd had h2 with ⟨t₂, ht₂, heq2⟩ | hnb2
  · have htv₁ := hSv t₁ ht₁; have htv₂ := hSv t₂ ht₂
    have hneq_t : t₁ ≠ t₂ := fun h ↦ by
      subst h
      have hsub : ({a, b, c, d} : Finset (Option ι)) ⊆ {none, some v, some t₁} := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact heq1 ▸ by simp
        · exact heq1 ▸ by simp
        · exact heq1 ▸ by simp
        · exact heq2 ▸ by simp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]), card_triple hbc hbd hcd,
        card_triple (by simp) (by simp) (by simp [htv₁.symm])] at hle; omega
    have hmem_pair : ∀ x, x ∈ ({none, some v, some t₁} : Finset (Option ι)) →
        x ∈ ({none, some v, some t₂} : Finset (Option ι)) → x = none ∨ x = some v :=
      fun x hx1 hx2 ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact hx2.elim (fun h ↦ by simp at h) fun h ↦
            h.elim (fun h' ↦ (htv₁ (Option.some_injective _ h')).elim)
              fun h' ↦ (hneq_t (Option.some_injective _ h')).elim
    have ha_nv := hmem_pair a (heq1 ▸ by simp) (heq2 ▸ by simp)
    have hb_nv := hmem_pair b (heq1 ▸ by simp) (heq2 ▸ by simp)
    have hc_eq : c = some t₁ := by
      have hc1 := hmem_t heq1 c (by simp)
      rcases ha_nv with rfl | rfl <;> rcases hb_nv with rfl | rfl <;>
        first | exact (hab rfl).elim | (rcases hc1 with rfl | rfl | rfl <;>
          first | exact (hac rfl).elim | exact (hbc rfl).elim | rfl)
    have hd_eq : d = some t₂ := by
      have hd2 := hmem_t heq2 d (by simp)
      rcases ha_nv with rfl | rfl <;> rcases hb_nv with rfl | rfl <;>
        first | exact (hab rfl).elim | (rcases hd2 with rfl | rfl | rfl <;>
          first | exact (had rfl).elim | exact (hbd rfl).elim | rfl)
    subst hc_eq; subst hd_eq
    rcases ha_nv with rfl | rfl <;> rcases hb_nv with rfl | rfl
    · exact (hab rfl).elim
    · rw [heval_new htv₁, heval_new htv₂]; exact hval_ne t₁ ht₁ t₂ ht₂ hneq_t
    · rw [(halt' none (some v) (some t₁) (by simp) (by simp [htv₁.symm]) (by simp)
          ((mem_splitComplex_none_v_t htv₁).mpr ht₁)).1,
        (halt' none (some v) (some t₂) (by simp) (by simp [htv₂.symm]) (by simp)
          ((mem_splitComplex_none_v_t htv₂).mpr ht₂)).1, heval_new htv₁, heval_new htv₂]
      exact fun h ↦ hval_ne t₁ ht₁ t₂ ht₂ hneq_t (Bool.not_inj h)
    · exact (hab rfl).elim
  · exact hmixed ht₁ hab hac hbc had hbd hcd heq1 h2 hnb2
  · exact (hmixed ht₂ hab had hbd hac hbc hcd.symm heq2 h1 hnb1).symm
  · obtain ⟨ha1, hb1, hc1, hm1⟩ := hnot_both hab hbc hac h1 hnb1
    obtain ⟨_, hb2, hc2, hm2⟩ := hnot_both hab hbd had h2 hnb2
    have hcd_π : π c ≠ π d := fun heq ↦ by
      rcases c with _ | c <;> rcases d with _ | d
      · exact hcd rfl
      · have hdv : d = v := heq.symm; subst d
        rcases a with _ | a; · exact hac rfl
        rcases b with _ | b; · exact hbc rfl
        have ha_v : a ≠ v := fun h ↦ had (by simp [h])
        have hb_v : b ≠ v := fun h ↦ hbd (by simp [h])
        exact ((mem_splitComplex_v_xy ha1 (Ne.symm ha_v) (Ne.symm hb_v)).mp
            (triple_comm231 (some v) (some a) (some b) ▸ h2)).1
          ((mem_splitComplex_none_xy ha1 (Ne.symm ha_v) (Ne.symm hb_v)).mp
            (triple_comm231 none (some a) (some b) ▸ h1)).1
      · have hcv : c = v := heq; subst c
        rcases a with _ | a; · exact had rfl
        rcases b with _ | b; · exact hbd rfl
        have ha_v : a ≠ v := fun h ↦ hac (by simp [h])
        have hb_v : b ≠ v := fun h ↦ hbc (by simp [h])
        exact ((mem_splitComplex_v_xy ha1 (Ne.symm ha_v) (Ne.symm hb_v)).mp
            (triple_comm231 (some v) (some a) (some b) ▸ h1)).1
          ((mem_splitComplex_none_xy ha1 (Ne.symm ha_v) (Ne.symm hb_v)).mp
            (triple_comm231 none (some a) (some b) ▸ h2)).1
      · exact hcd (congrArg some heq)
    simp only [o', hnb1, hnb2, ↓reduceIte]
    exact hcompat (π a) (π b) (π c) (π d) ha1 hc1 hb1 hc2 hb2 hcd_π hm1 hm2

end CornerSplitHelpers

/-! ### 2. Corner splitting theorems on closed surface triangulations -/

section CornerSplitTheorems

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

/-- Corner splitting preserves `IsClosedSurfaceTriangulation`. -/
theorem IsClosedSurfaceTriangulation.isClosedSurfaceTriangulation_cornerSplit
    (hK : K.IsClosedSurfaceTriangulation) {u v w : ι} {E₁ : Set (Finset ι)}
    (harc : IsLinkArc (K.vertexLink v) u w E₁) :
    (K.cornerSplit u v w E₁).IsClosedSurfaceTriangulation := by
  classical
  have _ : Finite ι := hK.isSurfaceTriangulation.finite
  obtain ⟨huw, hvu, hvw⟩ := isCorner_iff.mp harc.isCorner
  have huv : u ≠ v := (oneSkeleton_adj.mp hvu).1.symm
  have hwv : w ≠ v := (oneSkeleton_adj.mp hvw).1.symm
  have hSv : ∀ t ∈ ({u, w} : Set ι), t ≠ v := fun t ht ↦ ht.elim (· ▸ huv) (· ▸ hwv)
  rw [cornerSplit_eq_splitComplex]
  let K' := splitComplex K v E₁ {u, w}
  obtain ⟨L₁, L₂, hP₁, hP₂, hinter, _, hend₁, hend₂, _, h1, h2, hV⟩ := linkArc_unpack harc
  have hpure_lk : ∀ a : Option ι, (K'.vertexLink a).IsPure 1 :=
    splitComplex_vertexLink_isPure_one hSv
  have hnone_lk : (K'.vertexLink none).IsLinkCycle := by
    have hP₁p := (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP₁).2.1
    have hcore₁ := emb_core Function.Embedding.some hP₁p (embL_pure hP₁p) (embL_adj L₁)
    refine isLinkCycle_closeLinkPath (z := some v)
      (isLinkPath_of_emb Function.Embedding.some (embL_pure hP₁p) (embL_adj L₁) hP₁)
      (fun h ↦ huw (Option.some_injective _ h)) (by
        rw [hcore₁.1]; rintro ⟨a, ha, hav⟩
        simp only [Function.Embedding.some_apply, Option.some.injEq] at hav; subst a
        exact K.oneSkeleton.loopless.irrefl v
          (mem_vertices_vertexLink_iff.mp ((hV v).mpr (Or.inl ha))))
      (by rw [embL_endpoints hP₁ hend₁, Set.image_pair]) (hpure_lk none) fun x y ↦ ?_
    rw [splitComplex_none_link_adj hSv, embL_adj]
    constructor
    · rintro (⟨a, b, rfl, rfl, he1, hlk⟩ | ⟨rfl, t, rfl | rfl, rfl⟩ | ⟨rfl, t, rfl | rfl, rfl⟩)
      · exact Or.inl ⟨a, b, rfl, rfl, (h1 a b).mp ⟨he1, hlk⟩⟩
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
    · rintro (⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
      · exact Or.inl ⟨a, b, rfl, rfl, (h1 a b).mpr hab⟩
      · exact Or.inr (Or.inl ⟨rfl, u, Or.inl rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, w, Or.inr rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, u, Or.inl rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, w, Or.inr rfl, rfl⟩)
  have hv_lk : (K'.vertexLink (some v)).IsLinkCycle := by
    have hP₂p := (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP₂).2.1
    have hcore₂ := emb_core Function.Embedding.some hP₂p (embL_pure hP₂p) (embL_adj L₂)
    refine isLinkCycle_closeLinkPath (z := none)
      (isLinkPath_of_emb Function.Embedding.some (embL_pure hP₂p) (embL_adj L₂) hP₂)
      (fun h ↦ huw (Option.some_injective _ h))
      (by rw [hcore₂.1]; rintro ⟨_, _, h⟩; simp [Function.Embedding.some_apply] at h)
      (by rw [embL_endpoints hP₂ hend₂, Set.image_pair]) (hpure_lk (some v)) fun x y ↦ ?_
    rw [splitComplex_v_link_adj hSv, embL_adj]
    constructor
    · rintro (⟨a, b, rfl, rfl, he1, hlk⟩ | ⟨rfl, t, rfl | rfl, rfl⟩ | ⟨rfl, t, rfl | rfl, rfl⟩)
      · exact Or.inl ⟨a, b, rfl, rfl, (h2 a b).mp ⟨he1, hlk⟩⟩
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
    · rintro (⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
      · exact Or.inl ⟨a, b, rfl, rfl, (h2 a b).mpr hab⟩
      · exact Or.inr (Or.inl ⟨rfl, u, Or.inl rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, w, Or.inr rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, u, Or.inl rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, w, Or.inr rfl, rfl⟩)
  have hother_lk : ∀ x : ι, x ≠ v → (K'.vertexLink (some x)).IsLinkCycle := fun x hx ↦ by
    have hKcyc := isInteriorVertex_iff.mp (hK.isInteriorVertex x)
    have hKcycp := (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hKcyc).2.1
    let Lx := K.vertexLink x
    by_cases hvLx : v ∈ Lx.vertices
    · obtain ⟨y₁, y₂, hyne, hnb⟩ := Set.ncard_eq_two.mp
        ((PreAbstractSimplicialComplex.isLinkCycle_iff.mp hKcyc).2.2.2.2 v hvLx)
      have hy_vk : ∀ y, Lx.oneSkeleton.Adj v y → (K.vertexLink v).oneSkeleton.Adj x y :=
        fun y h ↦ by
          obtain ⟨hne, hxv, hxy, hm⟩ := oneSkeleton_vertexLink_adj_iff.mp h
          exact oneSkeleton_vertexLink_adj_iff.mpr ⟨hxy, hxv.symm, hne, triple_comm12 x v y ▸ hm⟩
      have hvy₁ : Lx.oneSkeleton.Adj v y₁ :=
        show y₁ ∈ {w | Lx.oneSkeleton.Adj v w} from hnb ▸ Set.mem_insert y₁ {y₂}
      have hvy₂ : Lx.oneSkeleton.Adj v y₂ :=
        show y₂ ∈ {w | Lx.oneSkeleton.Adj v w} from
          hnb ▸ Set.mem_insert_of_mem y₁ (Set.mem_singleton y₂)
      have hsplit : ∀ yA yB, yA ≠ yB → {w | Lx.oneSkeleton.Adj v w} = {yA, yB} →
          ({x, yA} : Finset ι) ∈ E₁ → ({x, yB} : Finset ι) ∉ E₁ →
          (K'.vertexLink (some x)).IsLinkCycle := fun yA yB hneAB hnbAB heA heB ↦ by
        have hxS : x ∈ ({u, w} : Set ι) := hinter ▸
          ⟨PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj
              ((h1 x yA).mp ⟨heA, hy_vk yA (show yA ∈ {w | Lx.oneSkeleton.Adj v w} from
                hnbAB ▸ Set.mem_insert _ _)⟩).symm,
           PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj
              ((h2 x yB).mp ⟨heB, hy_vk yB (show yB ∈ {w | Lx.oneSkeleton.Adj v w} from
                hnbAB ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩).symm⟩
        have hcorex := emb_core Function.Embedding.some hKcycp (embL_pure hKcycp) (embL_adj Lx)
        refine isLinkCycle_splitVertex
          (isLinkCycle_of_emb Function.Embedding.some (embL_pure hKcycp) (embL_adj Lx) hKcyc)
          (hcorex.1 ▸ ⟨v, hvLx, rfl⟩)
          (by rw [hcorex.1]; rintro ⟨_, _, h⟩; simp [Function.Embedding.some_apply] at h)
          (fun h ↦ hneAB (Option.some_injective _ h)) (by
            have hnb' := hcorex.2.1 v; simp only [Function.Embedding.some_apply] at hnb'
            rw [hnb', hnbAB, Set.image_pair]) (hpure_lk (some x))
          (splitComplex_other_link_split_adj hSv hx hxS hneAB hnbAB heA heB)
      have hsame_lk : (({x, y₁} : Finset ι) ∈ E₁ ↔ ({x, y₂} : Finset ι) ∈ E₁) →
          (K'.vertexLink (some x)).IsLinkCycle := fun hiff ↦ by
        have hxnot : x ∉ ({u, w} : Set ι) := fun hxS ↦ by
          by_cases h1e : ({x, y₁} : Finset ι) ∈ E₁
          · have hdeg := (hend₁.symm ▸ hxS).2
            have hle := Set.ncard_le_ncard
              (show ({y₁, y₂} : Set ι) ⊆ {y | L₁.oneSkeleton.Adj x y} from
                fun z hz ↦ hz.elim (fun h ↦ h ▸ (h1 x y₁).mp ⟨h1e, hy_vk y₁ hvy₁⟩)
                  (fun h ↦ h ▸ (h1 x y₂).mp ⟨hiff.mp h1e, hy_vk y₂ hvy₂⟩))
              (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet
                (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP₁).1 x)
            rw [Set.ncard_pair hyne, hdeg] at hle; omega
          · have hdeg := (hend₂.symm ▸ hxS).2
            have hle := Set.ncard_le_ncard
              (show ({y₁, y₂} : Set ι) ⊆ {y | L₂.oneSkeleton.Adj x y} from
                fun z hz ↦ hz.elim (fun h ↦ h ▸ (h2 x y₁).mp ⟨h1e, hy_vk y₁ hvy₁⟩)
                  (fun h ↦ h ▸ (h2 x y₂).mp ⟨mt hiff.mpr h1e, hy_vk y₂ hvy₂⟩))
              (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet
                (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP₂).1 x)
            rw [Set.ncard_pair hyne, hdeg] at hle; omega
        obtain ⟨φ, hφ⟩ := splitComplex_other_link_same (K := K) (E₁ := E₁) hSv hx hxnot
          fun a b ha hb ↦ by
            have ha' : a = y₁ ∨ a = y₂ := by simpa using (show a ∈ ({y₁, y₂} : Set ι) from hnb ▸ ha)
            have hb' : b = y₁ ∨ b = y₂ := by simpa using (show b ∈ ({y₁, y₂} : Set ι) from hnb ▸ hb)
            rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
            · rfl
            · exact hiff
            · exact hiff.symm
            · rfl
        exact isLinkCycle_of_emb φ (hpure_lk (some x)) hφ hKcyc
      by_cases h1e : ({x, y₁} : Finset ι) ∈ E₁ <;> by_cases h2e : ({x, y₂} : Finset ι) ∈ E₁
      · exact hsame_lk (iff_of_true h1e h2e)
      · exact hsplit y₁ y₂ hyne hnb h1e h2e
      · exact hsplit y₂ y₁ hyne.symm (hnb.trans (Set.pair_comm _ _)) h2e h1e
      · exact hsame_lk (iff_of_false h1e h2e)
    · have hxnot : x ∉ ({u, w} : Set ι) := fun hxS ↦ hvLx (mem_vertices_vertexLink_iff.mpr
        (by rcases hxS with rfl | rfl <;> [exact hvu.symm; exact hvw.symm]))
      obtain ⟨φ, hφ⟩ := splitComplex_other_link_same (K := K) (E₁ := E₁) hSv hx hxnot
        fun a _ ha _ ↦
          (hvLx (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj ha.symm)).elim
      exact isLinkCycle_of_emb φ (hpure_lk (some x)) hφ hKcyc
  refine isClosedSurfaceTriangulation_iff.mpr ⟨isSurfaceTriangulation_iff.mpr
    ⟨inferInstance, splitComplex_connected hK.isSurfaceTriangulation ⟨u, Set.mem_insert u _⟩,
      fun a ↦ ?_⟩, fun a ↦ isInteriorVertex_iff.mpr ?_⟩
  · rcases a with _ | x
    · exact Or.inl hnone_lk
    · by_cases hx : x = v
      · subst hx; exact Or.inl hv_lk
      · exact Or.inl (hother_lk x hx)
  · rcases a with _ | x
    · exact hnone_lk
    · by_cases hx : x = v
      · subst hx; exact hv_lk
      · exact hother_lk x hx

/-- Corner splitting preserves the Euler characteristic of a closed surface triangulation. -/
theorem IsClosedSurfaceTriangulation.eulerChar_cornerSplit
    (hK : K.IsClosedSurfaceTriangulation) {u v w : ι} {E₁ : Set (Finset ι)}
    (harc : IsLinkArc (K.vertexLink v) u w E₁) :
    (K.cornerSplit u v w E₁).eulerChar = K.eulerChar := by
  classical
  have hfin : Finite ι := hK.isSurfaceTriangulation.finite
  have hK' := hK.isClosedSurfaceTriangulation_cornerSplit harc
  obtain ⟨huw, hvu, hvw⟩ := isCorner_iff.mp harc.isCorner
  have hSv : ∀ t ∈ ({u, w} : Set ι), t ≠ v :=
    fun t ht ↦ ht.elim (· ▸ (oneSkeleton_adj.mp hvu).1.symm) (· ▸ (oneSkeleton_adj.mp hvw).1.symm)
  have hf2' := hK'.faceCount_two_eq
  have hf2 := hK.faceCount_two_eq
  rw [faceCount_zero_eq_natCard, natCard_option hfin] at hf2'
  rw [faceCount_zero_eq_natCard] at hf2
  have hfc2 : (K.cornerSplit u v w E₁).faceCount 2 = K.faceCount 2 + 2 := by
    rw [cornerSplit_eq_splitComplex, splitComplex_faceCount_two hfin hSv, Set.ncard_pair huw]
  omega

/-- Corner splitting preserves combinatorial orientability (assuming `IsLinkArc`). -/
theorem isCombinatoriallyOrientable_cornerSplit_iff {u v w : ι} {E₁ : Set (Finset ι)}
    (harc : IsLinkArc (K.vertexLink v) u w E₁) :
    (K.cornerSplit u v w E₁).IsCombinatoriallyOrientable ↔ K.IsCombinatoriallyOrientable := by
  classical
  obtain ⟨huw, hvu, hvw⟩ := isCorner_iff.mp harc.isCorner
  have huv : u ≠ v := (oneSkeleton_adj.mp hvu).1.symm
  have hwv : w ≠ v := (oneSkeleton_adj.mp hvw).1.symm
  have hSv : ∀ t ∈ ({u, w} : Set ι), t ≠ v := fun t ht ↦ ht.elim (· ▸ huv) (· ▸ hwv)
  obtain ⟨L₁, L₂, hP₁, _, hinter, _, hend₁, _, _, h1, h2, _⟩ := linkArc_unpack harc
  rw [cornerSplit_eq_splitComplex]
  refine ⟨splitComplex_orientable_mp fun b c d hvb hvc hvd hbc hbd _ hv1 hv2 he1 he2 ↦
      hinter ▸ ⟨PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj
          ((h1 b c).mp ⟨he1, oneSkeleton_vertexLink_adj_iff.mpr ⟨hbc, hvb, hvc, hv1⟩⟩).symm,
        PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj
          ((h2 b d).mp ⟨he2, oneSkeleton_vertexLink_adj_iff.mpr ⟨hbd, hvb, hvd, hv2⟩⟩).symm⟩,
    fun hK ↦ splitComplex_orientable_mpr hSv hK fun o halt hcompat ↦ ?_⟩
  have huL₁ := hend₁.symm ▸ Set.mem_insert u {w}
  have hwL₁ := hend₁.symm ▸ Set.mem_insert_of_mem u (Set.mem_singleton w)
  obtain ⟨u₁, hu₁⟩ := Set.ncard_eq_one.mp huL₁.2
  obtain ⟨w₁, hw₁⟩ := Set.ncard_eq_one.mp hwL₁.2
  have huu₁ : L₁.oneSkeleton.Adj u u₁ :=
    show u₁ ∈ {y | L₁.oneSkeleton.Adj u y} from hu₁ ▸ Set.mem_singleton u₁
  have hww₁ : L₁.oneSkeleton.Adj w w₁ :=
    show w₁ ∈ {y | L₁.oneSkeleton.Adj w y} from hw₁ ▸ Set.mem_singleton w₁
  obtain ⟨q₀⟩ := (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP₁).2.2.2.1 u huL₁.1 w hwL₁.1
  have ⟨q, hqp⟩ : ∃ q : L₁.oneSkeleton.Walk u₁ w, (SimpleGraph.Walk.cons huu₁ q).IsPath := by
    obtain ⟨q₀, hqp₀⟩ := q₀.toPath
    cases q₀ with
    | nil => exact (huw rfl).elim
    | @cons _ b _ hub q' =>
      have hbu₁ : b = u₁ :=
        Set.mem_singleton_iff.mp (show b ∈ ({u₁} : Set ι) from hu₁ ▸ hub)
      subst hbu₁; exact ⟨q', hqp₀⟩
  have hwalk := orient_along_walk (fun x y h ↦ ((h1 x y).mpr h).2) halt hcompat huu₁ q hqp
    fun x hwx ↦ Set.mem_singleton_iff.mp (show x ∈ ({w₁} : Set ι) from hw₁ ▸ hwx)
  obtain ⟨hu₁ne, _, hvu₁, hmu₁⟩ := oneSkeleton_vertexLink_adj_iff.mp ((h1 u u₁).mpr huu₁).2
  obtain ⟨hwne, hvw', hvw₁, hmw⟩ := oneSkeleton_vertexLink_adj_iff.mp ((h1 w w₁).mpr hww₁).2
  have hflip_w : o v w w₁ = !o v u u₁ := by
    rw [hwalk]; exact (halt v w₁ w hvw₁ hwne.symm hvw' (triple_comm23 v w w₁ ▸ hmw)).2
  refine ⟨fun t ↦ if t = u then o v u u₁ else o v w w₁, ?_, ?_, ?_⟩
  · intro t ht x hxv hxt hm he1
    have htx : L₁.oneSkeleton.Adj t x := (h1 t x).mp
      ⟨he1, oneSkeleton_vertexLink_adj_iff.mpr ⟨hxt.symm, (hSv t ht).symm, hxv.symm, hm⟩⟩
    rcases ht with rfl | rfl
    · have : x = u₁ := Set.mem_singleton_iff.mp (show x ∈ ({u₁} : Set ι) from hu₁ ▸ htx)
      subst this; simp
    · have : x = w₁ := Set.mem_singleton_iff.mp (show x ∈ ({w₁} : Set ι) from hw₁ ▸ htx)
      subst this; simp [huw.symm]
  · intro t ht x hxv hxt hm he2
    rcases ht with htu | htw
    · subst htu
      have hne := hcompat v t u₁ x huv.symm hvu₁ hu₁ne hxv.symm hxt.symm
        (fun h ↦ he2 (h.symm ▸ ((h1 t u₁).mpr huu₁).1)) hmu₁ hm
      simp only [↓reduceIte]
      cases ha : o v t u₁ <;> cases hb : o v t x <;>
        [exact (hne (ha.trans hb.symm)).elim; rfl; rfl; exact (hne (ha.trans hb.symm)).elim]
    · have htw' : t = w := Set.mem_singleton_iff.mp htw; subst htw'
      have hne := hcompat v t w₁ x hwv.symm hvw₁ hwne hxv.symm hxt.symm
        (fun h ↦ he2 (h.symm ▸ ((h1 t w₁).mpr hww₁).1)) hmw hm
      simp only [huw.symm, ↓reduceIte]
      cases ha : o v t w₁ <;> cases hb : o v t x <;>
        [exact (hne (ha.trans hb.symm)).elim; rfl; rfl; exact (hne (ha.trans hb.symm)).elim]
  · intro t₁ ht₁ t₂ ht₂ hne
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;>
      first | exact (hne rfl).elim | simp [huw.symm, hflip_w]

/-- Corner splitting preserves `IsProjectivePlaneTriangulation`. -/
theorem IsProjectivePlaneTriangulation.isProjectivePlaneTriangulation_cornerSplit
    (hK : K.IsProjectivePlaneTriangulation) {u v w : ι} {E₁ : Set (Finset ι)}
    (harc : IsLinkArc (K.vertexLink v) u w E₁) :
    (K.cornerSplit u v w E₁).IsProjectivePlaneTriangulation := by
  obtain ⟨hclosed, hno, hchi⟩ := isProjectivePlaneTriangulation_iff.mp hK
  exact isProjectivePlaneTriangulation_iff.mpr
    ⟨hclosed.isClosedSurfaceTriangulation_cornerSplit harc,
     mt (isCombinatoriallyOrientable_cornerSplit_iff harc).mp hno,
     (hclosed.eulerChar_cornerSplit harc).trans hchi⟩

/-- Corner splitting preserves `IsSphereTriangulation`. -/
theorem IsSphereTriangulation.isSphereTriangulation_cornerSplit
    (hK : K.IsSphereTriangulation) {u v w : ι} {E₁ : Set (Finset ι)}
    (harc : IsLinkArc (K.vertexLink v) u w E₁) :
    (K.cornerSplit u v w E₁).IsSphereTriangulation := by
  obtain ⟨hclosed, ho, hchi⟩ := isSphereTriangulation_iff.mp hK
  exact isSphereTriangulation_iff.mpr
    ⟨hclosed.isClosedSurfaceTriangulation_cornerSplit harc,
     (isCombinatoriallyOrientable_cornerSplit_iff harc).mpr ho,
     (hclosed.eulerChar_cornerSplit harc).trans hchi⟩

/-- The newly created edge `{none, some v}` in `cornerSplit` is a combinatorial cable. -/
theorem IsClosedSurfaceTriangulation.isCombinatorialCable_cornerSplit
    (hK : K.IsClosedSurfaceTriangulation) {u v w : ι} {E₁ : Set (Finset ι)}
    (harc : IsLinkArc (K.vertexLink v) u w E₁) :
    (K.cornerSplit u v w E₁).IsCombinatorialCable none (some v) := by
  classical
  have hfin : Finite ι := hK.isSurfaceTriangulation.finite
  have hK' := hK.isClosedSurfaceTriangulation_cornerSplit harc
  have hcard' : 5 ≤ Nat.card (Option ι) := by
    rw [natCard_option hfin]; have := hK.four_le_natCard; omega
  obtain ⟨_, hvu, hvw⟩ := isCorner_iff.mp harc.isCorner
  have huv : u ≠ v := (oneSkeleton_adj.mp hvu).1.symm
  have hwv : w ≠ v := (oneSkeleton_adj.mp hvw).1.symm
  have hadj : (K.cornerSplit u v w E₁).oneSkeleton.Adj none (some v) := by
    rw [cornerSplit_eq_splitComplex, oneSkeleton_adj]
    exact ⟨by simp, ((splitComplex K v E₁ {u, w}).isRelLowerSet_faces
      ((mem_splitComplex_none_v_t (S := {u, w}) huv).mpr (Or.inl rfl))).2
      (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)⟩
  refine isCombinatorialCable_iff.mpr ⟨hadj, fun hrod ↦ ?_⟩
  rw [hK'.isCombinatorialRod_iff_inNonfacialTriangle hcard', inNonfacialTriangle_iff] at hrod
  obtain ⟨t, hnf⟩ := hrod
  obtain ⟨_, ht2, ht3, _, ha2, ha3, hnotmem⟩ := isNonfacialTriangle_iff_not_mem.mp hnf
  rcases t with _ | x
  · exact (ht3 rfl).elim
  · have hxv : x ≠ v := fun h ↦ ht2 (by simp [h])
    obtain ⟨L₁, L₂, _, _, hinter, _, _, _, _, h1, h2, _⟩ := linkArc_unpack harc
    have hnotS : x ∉ ({u, w} : Set ι) := fun hxS ↦ hnotmem (by
      rw [cornerSplit_eq_splitComplex]; exact (mem_splitComplex_none_v_t hxv).mpr hxS)
    have hxL₁ : x ∈ L₁.vertices := by
      obtain ⟨_, hm⟩ := oneSkeleton_adj.mp ha3
      obtain ⟨τ, hτ, hsub, hcard⟩ := hK'.isSurfaceTriangulation.isPure_two.exists_coface hm
      rw [cornerSplit_eq_splitComplex] at hτ
      rcases (mem_splitComplex_iff.mp hτ).2 with hc1 | ⟨s, hs, hs_sub⟩ | ⟨_, _, _, _, hs_sub⟩ |
        ⟨e, he1, helk, hc, hs_sub⟩ | ⟨_, _, _, _, hs_sub⟩
      · omega
      · have hxs := hs_sub (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq, reduceCtorEq,
          false_or] at hxs
        exact (hnotS (hxs.resolve_left hxv ▸ hs)).elim
      · obtain ⟨_, _, hnone⟩ := hs_sub (hsub (Finset.mem_insert_self _ _)); simp at hnone
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
        have hxab : x = a ∨ x = b := by
          rcases hs_sub (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) with
            h0 | ⟨c, hc', hcx⟩
          · simp at h0
          · exact (Finset.mem_insert.mp (Option.some_injective _ hcx ▸ hc')).imp id
              Finset.mem_singleton.mp
        have hlk := PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab, helk⟩
        rcases hxab with rfl | rfl
        · exact PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj
            ((h1 _ _).mp ⟨he1, hlk⟩).symm
        · exact PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj
            ((h1 _ _).mp ⟨he1, hlk⟩)
      · rcases hs_sub (hsub (Finset.mem_insert_self _ _)) with h0 | ⟨_, _, h0⟩ <;> simp at h0
    have hxL₂ : x ∈ L₂.vertices := by
      obtain ⟨_, hm⟩ := oneSkeleton_adj.mp ha2
      obtain ⟨τ, hτ, hsub, hcard⟩ := hK'.isSurfaceTriangulation.isPure_two.exists_coface hm
      rw [cornerSplit_eq_splitComplex] at hτ
      rcases (mem_splitComplex_iff.mp hτ).2 with hc1 | ⟨s, hs, hs_sub⟩ | ⟨_, _, _, hvτ, hs_sub⟩ |
        ⟨e, _, helk, _, hs_sub⟩ | ⟨e, he1, helk, hc, hs_sub⟩
      · omega
      · have hxs := hs_sub (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq, reduceCtorEq,
          false_or] at hxs
        exact (hnotS (hxs.resolve_left hxv ▸ hs)).elim
      · obtain ⟨a, ha, hav⟩ := hs_sub (hsub (Finset.mem_insert_self _ _))
        exact (hvτ (Option.some_injective _ hav ▸ ha)).elim
      · rcases hs_sub (hsub (Finset.mem_insert_self _ _)) with h0 | ⟨a, ha, hav⟩
        · simp at h0
        · exact ((mem_vertexLink_iff.mp helk).2.1 (Option.some_injective _ hav ▸ ha)).elim
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
        have hxab : x = a ∨ x = b := by
          rcases hs_sub (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) with
            h0 | ⟨c, hc', hcx⟩
          · exact (hxv (Option.some_injective _ h0)).elim
          · exact (Finset.mem_insert.mp (Option.some_injective _ hcx ▸ hc')).imp id
              Finset.mem_singleton.mp
        have hlk := PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab, helk⟩
        rcases hxab with rfl | rfl
        · exact PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj
            ((h2 _ _).mp ⟨he1, hlk⟩).symm
        · exact PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj
            ((h2 _ _).mp ⟨he1, hlk⟩)
    exact hnotS (hinter ▸ ⟨hxL₁, hxL₂⟩)

end CornerSplitTheorems

/-! ### 3. Inverse identity: shrinking the split edge recovers `K` -/

section InverseIdentity

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

private def optionNeNoneEquiv (ι : Type*) : {y : Option ι // y ≠ none} ≃ ι where
  toFun x := Option.get x.val (Option.isSome_iff_ne_none.mpr x.property)
  invFun a := ⟨some a, Option.some_ne_none a⟩
  left_inv := fun ⟨y, hy⟩ ↦ by cases y with | none => exact (hy rfl).elim | some _ => rfl
  right_inv _ := rfl

/-- Shrinking the newly created edge `{some v, none}` of `K.cornerSplit u v w E₁` recovers `K`
up to canonical simplicial equivalence whenever `K` is pure $2$-dimensional and `⟨u, v, w⟩` is a
corner of `K`. -/
def edgeShrinkCornerSplitEquiv (hK : K.IsPure 2) {u v w : ι} (hc : K.IsCorner u v w)
    (E₁ : Set (Finset ι)) :
    ((K.cornerSplit u v w E₁).edgeShrink (some v) none
      (Option.some_ne_none v)).toPreAbstractSimplicialComplex.SimplicialEquiv
      K.toPreAbstractSimplicialComplex where
  toEquiv := optionNeNoneEquiv ι
  map_mem_iff' σ := by
    classical
    let e := optionNeNoneEquiv ι
    let π : Option ι → ι := Option.elim' v id
    have hcomp : ∀ a : Option ι, e (edgeShrinkMap (some v) none (Option.some_ne_none v) a) = π a :=
      fun a ↦ by
        cases a with
        | none => simp [e, optionNeNoneEquiv, π]
        | some x => simp [e, optionNeNoneEquiv, π]
    have hmap_eq : ∀ τ : Finset (Option ι),
        ((σ : Set {y : Option ι // y ≠ none}) =
            edgeShrinkMap (some v) none (Option.some_ne_none v) '' (τ : Set (Option ι))) ↔
          ((σ.map e.toEmbedding : Finset ι) : Set ι) = π '' (τ : Set (Option ι)) := fun τ ↦ by
      constructor
      · intro h
        rw [Finset.coe_map, h, Set.image_image]
        congr 1; ext a; exact hcomp a
      · intro h
        rw [Finset.coe_map] at h
        have h' : (σ : Set _) = e.symm '' (π '' (τ : Set (Option ι))) := by
          have := congrArg (e.symm '' ·) h
          simpa [Set.image_image] using this
        rw [h', Set.image_image]
        congr 1; ext a; rw [← hcomp a, e.symm_apply_apply]
    change σ.map e.toEmbedding ∈ K ↔
      σ ∈ (K.cornerSplit u v w E₁).edgeShrink (some v) none (Option.some_ne_none v)
    rw [mem_edgeShrink_iff_exists]
    obtain ⟨_, hvu, hvw⟩ := isCorner_iff.mp hc
    constructor
    · intro hρ
      have hρne : (σ.map e.toEmbedding).Nonempty := (K.isRelLowerSet_faces hρ).1
      have hσne : σ.Nonempty := Finset.map_nonempty.mp hρne
      obtain ⟨T, hTK, hρT, hTc⟩ := hK.exists_coface hρ
      by_cases hvT : v ∈ T
      · have her : T.erase v ∈ K.vertexLink v := mem_vertexLink_iff.mpr
          ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvT, hTc]; omega),
           Finset.notMem_erase v T, by rwa [Finset.insert_erase hvT]⟩
        have herc : (T.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvT, hTc]
        by_cases h1 : T.erase v ∈ E₁
        · let φ : ι → Option ι := fun x ↦ if x = v then none else some x
          refine ⟨hσne, (σ.map e.toEmbedding).image φ, mem_cornerSplit_iff.mpr
            ⟨hρne.image φ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨T.erase v, h1, her, herc,
              fun a ha ↦ ?_⟩))))⟩, (hmap_eq _).mpr ?_⟩
          · obtain ⟨x, hxρ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
            by_cases hxv : x = v
            · simp [φ, hxv]
            · exact Set.mem_insert_of_mem _
                ⟨x, Finset.mem_erase.mpr ⟨hxv, hρT hxρ⟩, by simp [φ, hxv]⟩
          · rw [Finset.coe_image, Set.image_image]
            have hπφ : ∀ x, π (φ x) = x := fun x ↦ by by_cases hxv : x = v <;> simp [π, φ, hxv]
            simp [hπφ]
        · refine ⟨hσne, (σ.map e.toEmbedding).map Function.Embedding.some, mem_cornerSplit_iff.mpr
            ⟨hρne.map, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨T.erase v, h1, her, herc,
              fun a ha ↦ ?_⟩))))⟩, (hmap_eq _).mpr ?_⟩
          · obtain ⟨x, hxρ, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
            by_cases hxv : x = v
            · exact hxv ▸ Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ ⟨x, Finset.mem_erase.mpr ⟨hxv, hρT hxρ⟩, rfl⟩
          · ext x; simp [π]
      · refine ⟨hσne, (σ.map e.toEmbedding).map Function.Embedding.some, mem_cornerSplit_iff.mpr
          ⟨hρne.map, Or.inr (Or.inr (Or.inr (Or.inl ⟨T, hTK, hTc, hvT, fun a ha ↦ ?_⟩)))⟩,
          (hmap_eq _).mpr ?_⟩
        · obtain ⟨x, hxρ, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
          exact ⟨x, hρT hxρ, rfl⟩
        · ext x; simp [π]
    · rintro ⟨hσne, τ, hτ, hset⟩
      have hρeq := (hmap_eq τ).mp hset
      have hρne : (σ.map e.toEmbedding).Nonempty := Finset.map_nonempty.mpr hσne
      have hsub_of : ∀ S : Finset ι, S ∈ K → (∀ a ∈ τ, π a ∈ S) → σ.map e.toEmbedding ∈ K :=
        fun S hSK hsub ↦ (K.isRelLowerSet_faces hSK).2 (fun x hx ↦ by
          obtain ⟨a, haτ, rfl⟩ := hρeq ▸ Finset.mem_coe.mpr hx
          exact hsub a haτ) hρne
      rcases (mem_cornerSplit_iff.mp hτ).2 with hc1 | hsu | hsw | ⟨T, hTK, _, _, hsub⟩ |
        ⟨f, _, hflk, _, hsub⟩ | ⟨f, _, hflk, _, hsub⟩
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
        have : σ.map e.toEmbedding = {π a} := Finset.coe_injective (by simpa using hρeq)
        rw [this]; exact K.singleton_mem (π a)
      · refine hsub_of {v, u} (oneSkeleton_adj.mp hvu).2 fun a ha ↦ ?_
        rcases hsu ha with rfl | rfl | rfl <;> simp [π]
      · refine hsub_of {v, w} (oneSkeleton_adj.mp hvw).2 fun a ha ↦ ?_
        rcases hsw ha with rfl | rfl | rfl <;> simp [π]
      · refine hsub_of T hTK fun a ha ↦ ?_
        obtain ⟨x, hxT, rfl⟩ := hsub ha; exact hxT
      · refine hsub_of (insert v f) (mem_vertexLink_iff.mp hflk).2.2 fun a ha ↦ ?_
        rcases hsub ha with rfl | ⟨x, hxf, rfl⟩
        · simp [π]
        · simp [π, Finset.mem_coe.mp hxf]
      · refine hsub_of (insert v f) (mem_vertexLink_iff.mp hflk).2.2 fun a ha ↦ ?_
        rcases hsub ha with rfl | ⟨x, hxf, rfl⟩
        · simp [π]
        · simp [π, Finset.mem_coe.mp hxf]

/-- Underlying map of `edgeShrinkCornerSplitEquiv`. -/
theorem edgeShrinkCornerSplitEquiv_def (hK : K.IsPure 2) {u v w : ι} (hc : K.IsCorner u v w)
    (E₁ : Set (Finset ι)) (x : {y : Option ι // y ≠ none}) :
    edgeShrinkCornerSplitEquiv hK hc E₁ x =
      Option.get x.val (Option.isSome_iff_ne_none.mpr x.property) := by rfl

/-- Evaluation of `edgeShrinkCornerSplitEquiv` on `⟨some a, h⟩`. -/
@[simp]
theorem edgeShrinkCornerSplitEquiv_apply_some (hK : K.IsPure 2) {u v w : ι}
    (hc : K.IsCorner u v w) (E₁ : Set (Finset ι)) (a : ι) (h : some a ≠ none) :
    edgeShrinkCornerSplitEquiv hK hc E₁ ⟨some a, h⟩ = a := by rfl

/-- Evaluation of the inverse of `edgeShrinkCornerSplitEquiv`. -/
@[simp]
theorem edgeShrinkCornerSplitEquiv_symm_apply (hK : K.IsPure 2) {u v w : ι}
    (hc : K.IsCorner u v w) (E₁ : Set (Finset ι)) (a : ι) :
    (edgeShrinkCornerSplitEquiv hK hc E₁).symm a = ⟨some a, Option.some_ne_none a⟩ := by rfl

end InverseIdentity

/-! ### 4. Non-vacuity and separation witnesses on `Fin 4` -/

section Witnesses

/-- Positive and negative witnesses for `IsCorner` on `Fin 4`. -/
theorem exists_isCorner_and_not_fin_four :
    (∃ K : AbstractSimplicialComplex (Fin 4), K.IsCorner 1 0 2) ∧
      (∃ K : AbstractSimplicialComplex (Fin 4), ¬ K.IsCorner 1 0 2) := by
  refine ⟨⟨sphereTetrahedron, isCorner_iff.mpr ⟨by decide,
      oneSkeleton_adj.mpr ⟨by decide, by
        rw [sphereTetrahedron_def, mem_standardSuccSimplexBoundary_iff]; decide⟩,
      oneSkeleton_adj.mpr ⟨by decide, by
        rw [sphereTetrahedron_def, mem_standardSuccSimplexBoundary_iff]; decide⟩⟩⟩,
    ⟨⊥, fun h ↦ ?_⟩⟩
  obtain ⟨_, hadj, _⟩ := isCorner_iff.mp h
  obtain ⟨hne, hm⟩ := oneSkeleton_adj.mp hadj
  obtain ⟨a, ha⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hm
  have h1 : ({(0 : Fin 4), 1} : Finset (Fin 4)).card = 1 := by rw [ha, Finset.card_singleton]
  have h2 : ({(0 : Fin 4), 1} : Finset (Fin 4)).card = 2 := Finset.card_pair hne
  omega

/-- Positive and negative witnesses for `IsLinkArc` on a closed surface triangulation of `Fin 4`. -/
theorem exists_isLinkArc_and_not_fin_four :
    (∃ (K : AbstractSimplicialComplex (Fin 4)) (E₁ : Set (Finset (Fin 4))),
      K.IsClosedSurfaceTriangulation ∧ IsLinkArc (K.vertexLink 0) 1 2 E₁) ∧
    (∃ (K : AbstractSimplicialComplex (Fin 4)) (E₁ : Set (Finset (Fin 4))),
      K.IsClosedSurfaceTriangulation ∧ ¬ IsLinkArc (K.vertexLink 0) 1 2 E₁) := by
  have hclosed : sphereTetrahedron.IsClosedSurfaceTriangulation :=
    (isSphereTriangulation_iff.mp isSphereTriangulation_sphereTetrahedron).1
  have hcyc : (sphereTetrahedron.vertexLink 0).IsLinkCycle :=
    isInteriorVertex_iff.mp (hclosed.isInteriorVertex 0)
  have hpair_sub : ∀ {a b x y : Fin 4}, a ≠ b →
      (x ≠ y ∧ ({x, y} : Finset (Fin 4)) ⊆ {a, b} ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
    intro a b x y hab
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hxy, rfl | rfl, rfl | rfl⟩
      · exact (hxy rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hxy rfl).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hab, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨hab.symm, Or.inr rfl, Or.inl rfl⟩
  let L₁ : PreAbstractSimplicialComplex (Fin 4) :=
    { faces := {σ : Finset (Fin 4) | σ.Nonempty ∧ σ ⊆ {1, 2}}
      isRelLowerSet_faces := fun _ ⟨h1, h2⟩ ↦ ⟨h1, fun {_} hsub hne ↦ ⟨hne, hsub.trans h2⟩⟩ }
  let L₂ : PreAbstractSimplicialComplex (Fin 4) :=
    { faces := {σ : Finset (Fin 4) | σ.Nonempty ∧ (σ ⊆ {1, 3} ∨ σ ⊆ {2, 3})}
      isRelLowerSet_faces := fun _ ⟨h1, h2⟩ ↦
        ⟨h1, fun {_} hsub hne ↦ ⟨hne, h2.imp (hsub.trans ·) (hsub.trans ·)⟩⟩ }
  let L₂a : PreAbstractSimplicialComplex (Fin 4) :=
    { faces := {σ : Finset (Fin 4) | σ.Nonempty ∧ σ ⊆ {1, 3}}
      isRelLowerSet_faces := fun _ ⟨h1, h2⟩ ↦ ⟨h1, fun {_} hsub hne ↦ ⟨hne, hsub.trans h2⟩⟩ }
  have hL₁_pure : L₁.IsPure 1 := PreAbstractSimplicialComplex.isPure_iff.mpr fun ρ ⟨_, hsub⟩ ↦
    ⟨{1, 2}, ⟨by decide, Finset.Subset.rfl⟩, hsub, by decide⟩
  have hL₁_adj : ∀ x y : Fin 4, L₁.oneSkeleton.Adj x y ↔ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
    intro x y; rw [PreAbstractSimplicialComplex.oneSkeleton_adj]
    change (x ≠ y ∧ ({x, y} : Finset (Fin 4)).Nonempty ∧ ({x, y} : Finset (Fin 4)) ⊆ {1, 2}) ↔ _
    simp only [Finset.insert_nonempty, true_and]; exact hpair_sub (by decide)
  have hL₁_path : L₁.IsLinkPath := isLinkPath_singleEdge (by decide) hL₁_pure hL₁_adj
  have hL₂a_pure : L₂a.IsPure 1 := PreAbstractSimplicialComplex.isPure_iff.mpr fun ρ ⟨_, hsub⟩ ↦
    ⟨{1, 3}, ⟨by decide, Finset.Subset.rfl⟩, hsub, by decide⟩
  have hL₂a_adj : ∀ x y : Fin 4, L₂a.oneSkeleton.Adj x y ↔ (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) := by
    intro x y; rw [PreAbstractSimplicialComplex.oneSkeleton_adj]
    change (x ≠ y ∧ ({x, y} : Finset (Fin 4)).Nonempty ∧ ({x, y} : Finset (Fin 4)) ⊆ {1, 3}) ↔ _
    simp only [Finset.insert_nonempty, true_and]; exact hpair_sub (by decide)
  have hL₂a_path : L₂a.IsLinkPath := isLinkPath_singleEdge (by decide) hL₂a_pure hL₂a_adj
  have hL₂_pure : L₂.IsPure 1 := PreAbstractSimplicialComplex.isPure_iff.mpr fun ρ ⟨_, hsub⟩ ↦
    hsub.elim (fun h ↦ ⟨{1, 3}, ⟨by decide, Or.inl Finset.Subset.rfl⟩, h, by decide⟩)
      (fun h ↦ ⟨{2, 3}, ⟨by decide, Or.inr Finset.Subset.rfl⟩, h, by decide⟩)
  have hL₂_adj : ∀ x y : Fin 4,
      L₂.oneSkeleton.Adj x y ↔ L₂a.oneSkeleton.Adj x y ∨ (x = 3 ∧ y = 2) ∨ (x = 2 ∧ y = 3) := by
    intro x y; rw [PreAbstractSimplicialComplex.oneSkeleton_adj, hL₂a_adj]
    change (x ≠ y ∧ ({x, y} : Finset (Fin 4)).Nonempty ∧
      (({x, y} : Finset (Fin 4)) ⊆ {1, 3} ∨ ({x, y} : Finset (Fin 4)) ⊆ {2, 3})) ↔ _
    simp only [Finset.insert_nonempty, true_and, and_or_left,
      hpair_sub (a := 1) (b := 3) (by decide), hpair_sub (a := 2) (b := 3) (by decide)]
    tauto
  have hL₂a_V : L₂a.vertices = {1, 3} := Set.ext fun x ↦ by
    rw [mem_vertices_iff_exists_adj hL₂a_pure]
    simp only [hL₂a_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.imp (·.1) (·.1),
      fun h ↦ h.elim (fun hx ↦ hx ▸ ⟨3, Or.inl ⟨rfl, rfl⟩⟩)
        (fun hx ↦ hx ▸ ⟨1, Or.inr ⟨rfl, rfl⟩⟩)⟩
  have hL₂_path : L₂.IsLinkPath := isLinkPath_attachEdge hL₂a_path (hL₂a_V ▸ by simp)
    (by rw [show {y | L₂a.oneSkeleton.Adj 3 y} = {1} from Set.ext fun y ↦ by
      simp only [Set.mem_ofPred_eq, hL₂a_adj, Set.mem_singleton_iff]; simp, Set.ncard_singleton])
    (by rw [hL₂a_V]; decide) hL₂_pure hL₂_adj
  have hL₁_V : L₁.vertices = {1, 2} := Set.ext fun x ↦ by
    rw [mem_vertices_iff_exists_adj hL₁_pure]
    simp only [hL₁_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.imp (·.1) (·.1),
      fun h ↦ h.elim (fun hx ↦ hx ▸ ⟨2, Or.inl ⟨rfl, rfl⟩⟩)
        (fun hx ↦ hx ▸ ⟨1, Or.inr ⟨rfl, rfl⟩⟩)⟩
  have hL₂_V : L₂.vertices = {1, 2, 3} := Set.ext fun x ↦ by
    rw [mem_vertices_iff_exists_adj hL₂_pure]
    simp only [hL₂_adj, hL₂a_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ by rcases h with (⟨rfl, _⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp,
      fun h ↦ h.elim (fun hx ↦ hx ▸ ⟨3, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩) fun h' ↦
        h'.elim (fun hx ↦ hx ▸ ⟨3, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)
          (fun hx ↦ hx ▸ ⟨1, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩)⟩
  have hL₁_end : {x ∈ L₁.vertices | ({y | L₁.oneSkeleton.Adj x y}).ncard = 1} = {1, 2} :=
    Set.ext fun x ↦ by
      simp only [Set.mem_ofPred_eq, hL₁_V, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      rcases h with rfl | rfl
      · rw [show {y | L₁.oneSkeleton.Adj 1 y} = {2} from Set.ext fun y ↦ by
          simp only [Set.mem_ofPred_eq, hL₁_adj, Set.mem_singleton_iff]; simp, Set.ncard_singleton]
      · rw [show {y | L₁.oneSkeleton.Adj 2 y} = {1} from Set.ext fun y ↦ by
          simp only [Set.mem_ofPred_eq, hL₁_adj, Set.mem_singleton_iff]; simp, Set.ncard_singleton]
  have hL₂_end : {x ∈ L₂.vertices | ({y | L₂.oneSkeleton.Adj x y}).ncard = 1} = {1, 2} :=
    Set.ext fun x ↦ by
      simp only [Set.mem_ofPred_eq, hL₂_V, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hcard⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [show {y | L₂.oneSkeleton.Adj 3 y} = {1, 2} from Set.ext fun y ↦ by
            simp only [Set.mem_ofPred_eq, hL₂_adj, hL₂a_adj, Set.mem_insert_iff,
              Set.mem_singleton_iff]; simp, Set.ncard_pair (by decide)] at hcard
          omega
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by
            rw [show {y | L₂.oneSkeleton.Adj 1 y} = {3} from Set.ext fun y ↦ by
              simp only [Set.mem_ofPred_eq, hL₂_adj, hL₂a_adj, Set.mem_singleton_iff]; simp,
              Set.ncard_singleton]⟩
        · exact ⟨Or.inr (Or.inl rfl), by
            rw [show {y | L₂.oneSkeleton.Adj 2 y} = {3} from Set.ext fun y ↦ by
              simp only [Set.mem_ofPred_eq, hL₂_adj, hL₂a_adj, Set.mem_singleton_iff]; simp,
              Set.ncard_singleton]⟩
  have hne0 : ∀ z : Fin 4, z ≠ 0 → z = 1 ∨ z = 2 ∨ z = 3 := by decide
  have hpos : IsLinkArc (sphereTetrahedron.vertexLink 0) 1 2 {{1, 2}} := by
    refine isLinkArc_iff.mpr ⟨hcyc, by decide, L₁, L₂, hL₁_path, hL₂_path, hL₁_end, hL₂_end, ?_,
      ?_, ?_, ?_⟩
    · ext x; simp only [Set.mem_inter_iff, hL₁_V, hL₂_V, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · ext e; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, L₁]
      refine ⟨?_, fun ⟨⟨_, hsub⟩, hc⟩ ↦ Finset.eq_of_subset_of_card_le hsub (by rw [hc]; decide)⟩
      rintro rfl; exact ⟨⟨by decide, Finset.Subset.rfl⟩, by decide⟩
    · ext e
      change (e ∈ sphereTetrahedron.vertexLink 0 ∧ e.card = 2) ↔
        (e ∈ L₁ ∧ e.card = 2) ∨ (e ∈ L₂ ∧ e.card = 2)
      rw [mem_vertexLink_iff, sphereTetrahedron_def, mem_standardSuccSimplexBoundary_iff]
      change _ ↔ ((e.Nonempty ∧ e ⊆ {1, 2}) ∧ e.card = 2) ∨
        ((e.Nonempty ∧ (e ⊆ {1, 3} ∨ e ⊆ {2, 3})) ∧ e.card = 2)
      constructor
      · rintro ⟨⟨_, h0e, _, _⟩, hc⟩
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
        rcases hne0 a (fun h ↦ h0e (by simp [h])) with rfl | rfl | rfl <;>
          rcases hne0 b (fun h ↦ h0e (by simp [h])) with rfl | rfl | rfl <;>
          first
          | exact (hab rfl).elim
          | exact Or.inl ⟨⟨by decide, by decide⟩, by decide⟩
          | exact Or.inr ⟨⟨by decide, Or.inl (by decide)⟩, by decide⟩
          | exact Or.inr ⟨⟨by decide, Or.inr (by decide)⟩, by decide⟩
      · rintro (⟨⟨_, hsub⟩, hc⟩ | ⟨⟨_, hsub⟩, hc⟩)
        · obtain rfl : e = {1, 2} := Finset.eq_of_subset_of_card_le hsub (by rw [hc]; decide)
          exact ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩
        · rcases hsub with h1 | h2
          · obtain rfl : e = {1, 3} := Finset.eq_of_subset_of_card_le h1 (by rw [hc]; decide)
            exact ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩
          · obtain rfl : e = {2, 3} := Finset.eq_of_subset_of_card_le h2 (by rw [hc]; decide)
            exact ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩
    · refine Set.disjoint_left.mpr fun e h1 h2 ↦ ?_
      obtain rfl : e = {1, 2} := Finset.eq_of_subset_of_card_le h1.1.2 (by rw [h1.2]; decide)
      rcases h2.1.2 with hsub | hsub <;> exact absurd hsub (by decide)
  refine ⟨⟨sphereTetrahedron, {{1, 2}}, hclosed, hpos⟩, ⟨sphereTetrahedron, ∅, hclosed, fun h ↦ ?_⟩⟩
  obtain ⟨_, _, L₁', _, hP₁', _, hend₁', _, _, hE₁, _, _⟩ := isLinkArc_iff.mp h
  obtain ⟨e, he, _, hc⟩ := (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP₁').2.1.exists_coface
    (PreAbstractSimplicialComplex.mem_vertices.mp (hend₁'.symm ▸ Set.mem_insert (1 : Fin 4) {2}).1)
  exact (hE₁.symm ▸ ⟨he, hc⟩ : e ∈ (∅ : Set (Finset (Fin 4))))

end Witnesses

end AbstractSimplicialComplex

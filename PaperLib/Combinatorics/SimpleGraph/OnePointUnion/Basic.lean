module

public import PaperLib.Combinatorics.SimpleGraph.Gluing
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

import Mathlib.Tactic.FinCases

/-!
# One-Point Unions of Simple Graphs, Binary Gluing, and Half-Plane Planar Gluing

Develops the generalized one-point union $I_x(G_i)_{i \in \iota}$ along distinguished basepoints
$x_i \in V_i$, its homogeneous $n$-fold power $I_x^n(G)$, the binary identification with
induced-subgraph gluing (`SimpleGraph.glue`), half-plane straight-line planar gluing, and
nontrivial vertex-type and straight-line planar butterfly witnesses.

## Main declarations

* **Generalized union & powers**: `SimpleGraph.onePointUnionSetoid`,
  `SimpleGraph.OnePointUnionVertex`, `SimpleGraph.onePointUnionMk`,
  `SimpleGraph.onePointUnionCenter`, `SimpleGraph.onePointUnionVertexEquiv`,
  `SimpleGraph.card_onePointUnionVertex`, `SimpleGraph.natCard_onePointUnionVertex`,
  `SimpleGraph.onePointUnion`, `SimpleGraph.onePointUnionEmb`,
  `SimpleGraph.Iso.onePointUnionReindex`, `SimpleGraph.Iso.onePointUnion`,
  `SimpleGraph.onePointUnionPower`, `SimpleGraph.onePointUnionPowerOneIso`,
  `SimpleGraph.Iso.onePointUnionPower`.
* **Binary one-point union**: `SimpleGraph.onePointUnionPairIso`, `SimpleGraph.onePointUnionPair`,
  `SimpleGraph.onePointUnionPairLift`, `SimpleGraph.neighborSet_onePointUnionPair_inl_ne`,
  `SimpleGraph.neighborSet_onePointUnionPair_inr_ne`,
  `SimpleGraph.neighborSet_onePointUnionPair_basepoint`, `SimpleGraph.onePointUnionPairComm`,
  `SimpleGraph.onePointUnionPairIsoOnePointUnion`.
* **Half-plane planar gluing**: `SimpleGraph.onePointUnionPairPlacement`,
  `SimpleGraph.isPlanarDrawing_onePointUnionPair_of_halfPlane`,
  `SimpleGraph.isStraightLinePlanar_onePointUnionPair_of_halfPlane`,
  `SimpleGraph.isTopologicallyPlanar_onePointUnionPair_of_halfPlane`,
  `SimpleGraph.isPlanarDrawing_onePointUnionPair_of_oppositeHalfPlane`,
  `SimpleGraph.isStraightLinePlanar_onePointUnionPair_of_oppositeHalfPlane`,
  `SimpleGraph.isTopologicallyPlanar_onePointUnionPair_of_oppositeHalfPlane`.
* **Witnesses**: `SimpleGraph.nontrivial_onePointUnionPair_top_fin2`,
  `SimpleGraph.nontrivial_onePointUnionPower_three_top_fin2`,
  `SimpleGraph.exists_isStraightLinePlanar_onePointUnionPair_nontrivial`.

## References

* Arun J Manattu, Athira Vinay, Aparna Lakshmanan S, *On a conjecture about the strong odd
  chromatic number of planar graphs*, arXiv:2602.03259 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Generalized One-Point Union and Homogeneous Powers -/

section GeneralizedOnePointUnion

variable {ι ι₁ ι₂ : Type*} {V : ι → Type*} {V₁ : ι₁ → Type*} {V₂ : ι₂ → Type*}

/-- Equivalence relation on `Σ i, V i` identifying all basepoints `⟨i, x i⟩` into a single
center while keeping all non-basepoint vertices distinct. -/
def onePointUnionSetoid (x : ∀ i, V i) : Setoid (Σ i, V i) where
  r a b := a = b ∨ (a.2 = x a.1 ∧ b.2 = x b.1)
  iseqv :=
    { refl _ := Or.inl rfl
      symm h := h.elim (fun h ↦ Or.inl h.symm) fun ⟨ha, hb⟩ ↦ Or.inr ⟨hb, ha⟩
      trans := by
        rintro a b c (rfl | ⟨ha, hb⟩) (rfl | ⟨hb', hc⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hb', hc⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hc⟩ }

lemma onePointUnionSetoid_r_iff (x : ∀ i, V i) (a b : Σ i, V i) :
    (onePointUnionSetoid x).r a b ↔ a = b ∨ (a.2 = x a.1 ∧ b.2 = x b.1) := Iff.rfl

@[simp] lemma onePointUnionSetoid_r_mk_same (x : ∀ i, V i) (i : ι) (u v : V i) :
    (onePointUnionSetoid x).r ⟨i, u⟩ ⟨i, v⟩ ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (congrArg (Sigma.mk i) h)⟩
  rcases h with h | ⟨hu, hv⟩
  · exact eq_of_heq (Sigma.mk.inj h).2
  · exact hu.trans hv.symm

lemma onePointUnionSetoid_r_mk (x : ∀ i, V i) (i j : ι) (u : V i) (v : V j) :
    (onePointUnionSetoid x).r ⟨i, u⟩ ⟨j, v⟩ ↔ (i = j ∧ HEq u v) ∨ (u = x i ∧ v = x j) := by
  rw [onePointUnionSetoid_r_iff, Sigma.mk.inj_iff]

@[simp] lemma onePointUnionSetoid_r_mk_of_ne (x : ∀ i, V i) {i j : ι} (hij : i ≠ j)
    (u : V i) (v : V j) : (onePointUnionSetoid x).r ⟨i, u⟩ ⟨j, v⟩ ↔ u = x i ∧ v = x j := by
  simp [onePointUnionSetoid_r_mk, hij]

/-- Vertex type of the generalized one-point union `I_x(G_i)_{i ∈ ι}` along `x : ∀ i, V i`. -/
abbrev OnePointUnionVertex (x : ∀ i, V i) : Type _ := Quotient (onePointUnionSetoid x)

/-- Canonical injection `V i → OnePointUnionVertex x`. -/
def onePointUnionMk (x : ∀ i, V i) (i : ι) (v : V i) : OnePointUnionVertex x :=
  Quotient.mk (onePointUnionSetoid x) ⟨i, v⟩

lemma onePointUnionMk_def (x : ∀ i, V i) (i : ι) (v : V i) :
    onePointUnionMk x i v = Quotient.mk (onePointUnionSetoid x) ⟨i, v⟩ := rfl

/-- Identified center vertex of `OnePointUnionVertex x` when `ι` is nonempty. -/
noncomputable def onePointUnionCenter [Nonempty ι] (x : ∀ i, V i) : OnePointUnionVertex x :=
  onePointUnionMk x (Classical.arbitrary ι) (x _)

lemma onePointUnionCenter_def [Nonempty ι] (x : ∀ i, V i) :
    onePointUnionCenter x = onePointUnionMk x (Classical.arbitrary ι) (x _) := rfl

lemma onePointUnionMk_center_eq (x : ∀ i, V i) (i j : ι) :
    onePointUnionMk x i (x i) = onePointUnionMk x j (x j) := Quotient.sound (Or.inr ⟨rfl, rfl⟩)

@[simp] lemma onePointUnionMk_eq_onePointUnionCenter [Nonempty ι] (x : ∀ i, V i) (i : ι) :
    onePointUnionMk x i (x i) = onePointUnionCenter x :=
  onePointUnionMk_center_eq x i (Classical.arbitrary ι)

/-- Each component inclusion `onePointUnionMk x i` into `OnePointUnionVertex x` is injective. -/
theorem onePointUnionMk_injective (x : ∀ i, V i) (i : ι) :
    Function.Injective (onePointUnionMk x i) := fun _ _ h ↦
  (onePointUnionSetoid_r_mk_same x i _ _).mp (Quotient.exact (s := onePointUnionSetoid x) h)

@[simp, grind =] lemma onePointUnionMk_inj (x : ∀ i, V i) (i : ι) {u v : V i} :
    onePointUnionMk x i u = onePointUnionMk x i v ↔ u = v :=
  (onePointUnionMk_injective x i).eq_iff

@[grind =] lemma onePointUnionMk_eq_iff (x : ∀ i, V i) {i j : ι} {u : V i} {v : V j} :
    onePointUnionMk x i u = onePointUnionMk x j v ↔
      (i = j ∧ HEq u v) ∨ (u = x i ∧ v = x j) :=
  (Quotient.eq (r := onePointUnionSetoid x)).trans (onePointUnionSetoid_r_mk x i j u v)

@[simp, grind =] lemma onePointUnionMk_eq_of_ne_iff (x : ∀ i, V i) {i j : ι} (hij : i ≠ j)
    {u : V i} {v : V j} : onePointUnionMk x i u = onePointUnionMk x j v ↔ u = x i ∧ v = x j := by
  rw [onePointUnionMk_eq_iff]; simp [hij]

@[simp, grind =] lemma onePointUnionMk_eq_center_iff [Nonempty ι] (x : ∀ i, V i)
    (i : ι) (v : V i) : onePointUnionMk x i v = onePointUnionCenter x ↔ v = x i := by
  rw [← onePointUnionMk_eq_onePointUnionCenter x i, onePointUnionMk_inj]

@[simp, grind =] lemma center_eq_onePointUnionMk_iff [Nonempty ι] (x : ∀ i, V i)
    (i : ι) (v : V i) : onePointUnionCenter x = onePointUnionMk x i v ↔ x i = v := by
  rw [eq_comm, onePointUnionMk_eq_center_iff, eq_comm]

lemma exists_onePointUnionMk (x : ∀ i, V i) (u : OnePointUnionVertex x) :
    ∃ i v, onePointUnionMk x i v = u := Quotient.inductionOn u fun ⟨i, v⟩ ↦ ⟨i, v, rfl⟩

/-- Decomposition of `OnePointUnionVertex x` into the center (`none`) and non-basepoints. -/
noncomputable def onePointUnionVertexEquiv [Nonempty ι] (x : ∀ i, V i) :
    OnePointUnionVertex x ≃ Option (Σ i, {v : V i // v ≠ x i}) := by
  classical
  refine
    { toFun := Quotient.lift
        (fun a : Σ i, V i ↦ if h : a.2 = x a.1 then none else some ⟨a.1, ⟨a.2, h⟩⟩)
        (fun ⟨i, u⟩ ⟨j, v⟩ h ↦ by
          rcases (onePointUnionSetoid_r_mk x i j u v).mp h with ⟨rfl, he⟩ | ⟨rfl, rfl⟩
          · obtain rfl := eq_of_heq he; rfl
          · simp)
      invFun := fun | none => onePointUnionCenter x | some ⟨i, v⟩ => onePointUnionMk x i v.val
      left_inv := fun u ↦ Quotient.inductionOn u fun ⟨i, v⟩ ↦ by
        by_cases hv : v = x i
        · simp only [Quotient.lift_mk, hv, ↓reduceDIte]
          change onePointUnionCenter x = onePointUnionMk x i (x i)
          rw [onePointUnionMk_eq_onePointUnionCenter]
        · simp only [Quotient.lift_mk, hv, ↓reduceDIte]; rfl
      right_inv := by
        rintro (_ | ⟨i, ⟨v, hv⟩⟩)
        · simp [onePointUnionCenter, onePointUnionMk]
        · simp [onePointUnionMk, hv] }

@[simp, grind =] lemma onePointUnionVertexEquiv_center [Nonempty ι] (x : ∀ i, V i) :
    onePointUnionVertexEquiv x (onePointUnionCenter x) = none := by
  simp [onePointUnionVertexEquiv, onePointUnionCenter, onePointUnionMk]

@[simp, grind =] lemma onePointUnionVertexEquiv_mk_of_ne [Nonempty ι] (x : ∀ i, V i)
    {i : ι} {v : V i} (hv : v ≠ x i) :
    onePointUnionVertexEquiv x (onePointUnionMk x i v) = some ⟨i, ⟨v, hv⟩⟩ := by
  simp [onePointUnionVertexEquiv, onePointUnionMk, hv]

@[simp, grind =] lemma onePointUnionVertexEquiv_symm_none [Nonempty ι] (x : ∀ i, V i) :
    (onePointUnionVertexEquiv x).symm none = onePointUnionCenter x := rfl

@[simp, grind =] lemma onePointUnionVertexEquiv_symm_some [Nonempty ι] (x : ∀ i, V i)
    (p : Σ i, {v : V i // v ≠ x i}) :
    (onePointUnionVertexEquiv x).symm (some p) = onePointUnionMk x p.1 p.2.val := rfl

/-- Finite vertex-count identity `|V(I_x(G_i))| + |ι| = 1 + ∑ i, |V_i|`. -/
theorem card_onePointUnionVertex [Nonempty ι] [Fintype ι] [∀ i, Fintype (V i)]
    (x : ∀ i, V i) [Fintype (OnePointUnionVertex x)] :
    Fintype.card (OnePointUnionVertex x) + Fintype.card ι = 1 + ∑ i, Fintype.card (V i) := by
  classical
  rw [Fintype.card_congr (onePointUnionVertexEquiv x), Fintype.card_option, Fintype.card_sigma]
  have hsum : ∑ i : ι, (Fintype.card {v : V i // v ≠ x i} + 1) = ∑ i : ι, Fintype.card (V i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have huniq : Fintype.card {v : V i // v = x i} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨x i, rfl⟩, fun ⟨_, hv⟩ ↦ Subtype.ext hv⟩
      rw [Fintype.card_subtype_compl (fun v ↦ v = x i), huniq]
      have hpos : 0 < Fintype.card (V i) := Fintype.card_pos_iff.mpr ⟨x i⟩
      omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    at hsum
  omega

/-- `Nat.card` vertex-count identity `|V(I_x(G_i))| + |ι| = 1 + ∑ i, |V_i|`. -/
theorem natCard_onePointUnionVertex [Nonempty ι] [Fintype ι] [∀ i, Finite (V i)] (x : ∀ i, V i) :
    Nat.card (OnePointUnionVertex x) + Nat.card ι = 1 + ∑ i, Nat.card (V i) := by
  classical
  have hfinV (i : ι) : Fintype (V i) := Fintype.ofFinite (V i)
  have hfinQ : Fintype (OnePointUnionVertex x) :=
    Fintype.ofEquiv _ (onePointUnionVertexEquiv x).symm
  simp only [Nat.card_eq_fintype_card]; exact card_onePointUnionVertex x

/-- **Generalized one-point union** $I_x(G_i)_{i \in \iota}$ identifying all basepoints `x i`. -/
def onePointUnion (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i) :
    SimpleGraph (OnePointUnionVertex x) where
  Adj u v := ∃ i a b, onePointUnionMk x i a = u ∧ onePointUnionMk x i b = v ∧ (G i).Adj a b
  symm := ⟨fun _ _ ⟨i, a, b, ha, hb, hadj⟩ ↦ ⟨i, b, a, hb, ha, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨i, _, _, ha, hb, hadj⟩ ↦
    hadj.ne (onePointUnionMk_injective x i (ha.trans hb.symm))⟩

lemma onePointUnion_def (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i) :
    (onePointUnion G x).Adj = fun u v ↦
      ∃ i a b, onePointUnionMk x i a = u ∧ onePointUnionMk x i b = v ∧ (G i).Adj a b := rfl

lemma onePointUnion_adj_iff (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i)
    (u v : OnePointUnionVertex x) : (onePointUnion G x).Adj u v ↔
      ∃ i a b, onePointUnionMk x i a = u ∧ onePointUnionMk x i b = v ∧ (G i).Adj a b := Iff.rfl

@[simp, grind =] theorem onePointUnion_adj_mk_mk (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i)
    (i : ι) (a b : V i) :
    (onePointUnion G x).Adj (onePointUnionMk x i a) (onePointUnionMk x i b) ↔ (G i).Adj a b := by
  refine ⟨?_, fun hadj ↦ ⟨i, a, b, rfl, rfl, hadj⟩⟩
  rintro ⟨j, a', b', ha, hb, hadj⟩
  rw [onePointUnionMk_eq_iff] at ha
  rcases ha with ⟨rfl, hea⟩ | ⟨rfl, rfl⟩
  · obtain rfl := eq_of_heq hea; rw [onePointUnionMk_inj] at hb; rwa [← hb]
  · rw [onePointUnionMk_eq_iff] at hb
    rcases hb with ⟨rfl, heb⟩ | ⟨hb', _⟩
    · obtain rfl := eq_of_heq heb; exact hadj
    · exact absurd hb'.symm hadj.ne

/-- Non-basepoint vertices coming from distinct summands are non-adjacent in `onePointUnion`. -/
theorem not_onePointUnion_adj_mk_of_ne (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i)
    {i j : ι} (hij : i ≠ j) {a : V i} {b : V j} (ha : a ≠ x i) (hb : b ≠ x j) :
    ¬ (onePointUnion G x).Adj (onePointUnionMk x i a) (onePointUnionMk x j b) := by
  rintro ⟨k, u, v, hu, hv, -⟩
  rw [onePointUnionMk_eq_iff] at hu hv
  rcases hu with ⟨rfl, -⟩ | ⟨-, ha'⟩
  · rcases hv with ⟨hjk, -⟩ | ⟨-, hb'⟩
    · exact hij hjk
    · exact hb hb'
  · exact ha ha'

@[simp, grind =] lemma onePointUnion_adj_center_mk_iff [Nonempty ι] (G : ∀ i, SimpleGraph (V i))
    (x : ∀ i, V i) (i : ι) (b : V i) :
    (onePointUnion G x).Adj (onePointUnionCenter x) (onePointUnionMk x i b) ↔
      (G i).Adj (x i) b := by
  rw [← onePointUnionMk_eq_onePointUnionCenter x i, onePointUnion_adj_mk_mk]

@[simp, grind =] lemma onePointUnion_adj_mk_center_iff [Nonempty ι] (G : ∀ i, SimpleGraph (V i))
    (x : ∀ i, V i) (i : ι) (a : V i) :
    (onePointUnion G x).Adj (onePointUnionMk x i a) (onePointUnionCenter x) ↔
      (G i).Adj a (x i) := by
  rw [← onePointUnionMk_eq_onePointUnionCenter x i, onePointUnion_adj_mk_mk]

/-- Open neighborhood of a non-basepoint vertex `onePointUnionMk x i a` (`a ≠ x i`). -/
theorem neighborSet_onePointUnionMk_ne (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i)
    {i : ι} {a : V i} (ha : a ≠ x i) :
    (onePointUnion G x).neighborSet (onePointUnionMk x i a) =
      onePointUnionMk x i '' (G i).neighborSet a := by
  ext u; obtain ⟨j, b, rfl⟩ := exists_onePointUnionMk x u
  refine ⟨fun hadj ↦ ?_, fun ⟨b', hb', hmk⟩ ↦ ?_⟩
  · by_cases hb : b = x j
    · subst hb; rw [onePointUnionMk_center_eq x j i, mem_neighborSet, onePointUnion_adj_mk_mk]
        at hadj; exact ⟨x i, hadj, (onePointUnionMk_center_eq x j i).symm⟩
    · by_cases hij : i = j
      · subst hij; rw [mem_neighborSet, onePointUnion_adj_mk_mk] at hadj; exact ⟨b, hadj, rfl⟩
      · exact False.elim (not_onePointUnion_adj_mk_of_ne G x hij ha hb hadj)
  · rw [mem_neighborSet, ← hmk, onePointUnion_adj_mk_mk]; exact hb'

/-- Open neighborhood of `onePointUnionMk x i (x i)` (available without `[Nonempty ι]`). -/
theorem neighborSet_onePointUnionMk_self (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i) (i : ι) :
    (onePointUnion G x).neighborSet (onePointUnionMk x i (x i)) =
      ⋃ j : ι, onePointUnionMk x j '' (G j).neighborSet (x j) := by
  ext u; obtain ⟨j, b, rfl⟩ := exists_onePointUnionMk x u
  simp only [mem_neighborSet, Set.mem_iUnion, Set.mem_image]
  refine ⟨fun hadj ↦ ?_, fun ⟨k, a, ha, hmk⟩ ↦ ?_⟩
  · rw [onePointUnionMk_center_eq x i j, onePointUnion_adj_mk_mk] at hadj; exact ⟨j, b, hadj, rfl⟩
  · rw [← hmk, onePointUnionMk_center_eq x i k, onePointUnion_adj_mk_mk]; exact ha

/-- Open neighborhood of the center vertex `onePointUnionCenter x`. -/
theorem neighborSet_onePointUnionMk_center [Nonempty ι] (G : ∀ i, SimpleGraph (V i))
    (x : ∀ i, V i) :
    (onePointUnion G x).neighborSet (onePointUnionCenter x) =
      ⋃ i : ι, onePointUnionMk x i '' (G i).neighborSet (x i) := by
  rw [← onePointUnionMk_eq_onePointUnionCenter x (Classical.arbitrary ι)]
  exact neighborSet_onePointUnionMk_self G x (Classical.arbitrary ι)

lemma disjoint_onePointUnionMk_image_neighborSet (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i)
    {i j : ι} (hij : i ≠ j) : Disjoint (onePointUnionMk x i '' (G i).neighborSet (x i))
      (onePointUnionMk x j '' (G j).neighborSet (x j)) := by
  rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, -, hmk⟩
  rw [onePointUnionMk_eq_of_ne_iff x hij.symm] at hmk; exact absurd hmk.2.symm ha.ne

/-- Canonical induced-subgraph embedding `G i ↪g onePointUnion G x`. -/
def onePointUnionEmb (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i) (i : ι) :
    G i ↪g onePointUnion G x where
  toFun := onePointUnionMk x i; inj' := onePointUnionMk_injective x i
  map_rel_iff' := onePointUnion_adj_mk_mk G x i _ _

@[simp, grind =] lemma onePointUnionEmb_apply (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i)
    (i : ι) (v : V i) : onePointUnionEmb G x i v = onePointUnionMk x i v := rfl

/-- Reindexing and basepoint-preserving isomorphism for generalized one-point unions. -/
def Iso.onePointUnionReindex {G₁ : ∀ i, SimpleGraph (V₁ i)} {G₂ : ∀ j, SimpleGraph (V₂ j)}
    {x₁ : ∀ i, V₁ i} {x₂ : ∀ j, V₂ j} (eι : ι₁ ≃ ι₂) (eV : ∀ i, G₁ i ≃g G₂ (eι i))
    (hx : ∀ i, eV i (x₁ i) = x₂ (eι i)) : onePointUnion G₁ x₁ ≃g onePointUnion G₂ x₂ := by
  let f : (Σ i, V₁ i) ≃ (Σ j, V₂ j) := Equiv.sigmaCongr eι fun i ↦ (eV i).toEquiv
  have hf_rel : ∀ a b : Σ i, V₁ i,
      (onePointUnionSetoid x₁).r a b ↔ (onePointUnionSetoid x₂).r (f a) (f b) := by
    intro ⟨i, u⟩ ⟨k, v⟩
    simp only [onePointUnionSetoid_r_iff, f.injective.eq_iff]
    refine or_congr Iff.rfl ?_
    have h₁ : eV i u = x₂ (eι i) ↔ u = x₁ i := by rw [← hx i]; exact (eV i).injective.eq_iff
    have h₂ : eV k v = x₂ (eι k) ↔ v = x₁ k := by rw [← hx k]; exact (eV k).injective.eq_iff
    exact (and_congr h₁ h₂).symm
  let q : OnePointUnionVertex x₁ ≃ OnePointUnionVertex x₂ := Quotient.congr f hf_rel
  refine { toEquiv := q, map_rel_iff' := fun {u v} ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ }
  · rcases h with ⟨j, c, d, hc, hd, hadj⟩; obtain ⟨i, rfl⟩ := eι.surjective j
    let a := (eV i).symm c; let b := (eV i).symm d
    have ha : q (onePointUnionMk x₁ i a) = q u := by
      change onePointUnionMk x₂ (eι i) (eV i a) = q u; simpa [a] using hc
    have hb : q (onePointUnionMk x₁ i b) = q v := by
      change onePointUnionMk x₂ (eι i) (eV i b) = q v; simpa [b] using hd
    refine ⟨i, a, b, q.injective ha, q.injective hb, (eV i).map_rel_iff.mp ?_⟩
    simpa [a, b] using hadj
  · rcases h with ⟨i, a, b, rfl, rfl, hadj⟩
    exact ⟨eι i, eV i a, eV i b, rfl, rfl, (eV i).map_rel_iff.mpr hadj⟩

@[simp, grind =] lemma Iso.onePointUnionReindex_mk {G₁ : ∀ i, SimpleGraph (V₁ i)}
    {G₂ : ∀ j, SimpleGraph (V₂ j)} {x₁ : ∀ i, V₁ i} {x₂ : ∀ j, V₂ j} (eι : ι₁ ≃ ι₂)
    (eV : ∀ i, G₁ i ≃g G₂ (eι i)) (hx : ∀ i, eV i (x₁ i) = x₂ (eι i)) (i : ι₁) (v : V₁ i) :
    Iso.onePointUnionReindex eι eV hx (onePointUnionMk x₁ i v) =
      onePointUnionMk x₂ (eι i) (eV i v) := rfl

@[simp, grind =] lemma Iso.onePointUnionReindex_symm_mk {G₁ : ∀ i, SimpleGraph (V₁ i)}
    {G₂ : ∀ j, SimpleGraph (V₂ j)} {x₁ : ∀ i, V₁ i} {x₂ : ∀ j, V₂ j} (eι : ι₁ ≃ ι₂)
    (eV : ∀ i, G₁ i ≃g G₂ (eι i)) (hx : ∀ i, eV i (x₁ i) = x₂ (eι i)) (i : ι₁) (w : V₂ (eι i)) :
    (Iso.onePointUnionReindex eι eV hx).symm (onePointUnionMk x₂ (eι i) w) =
      onePointUnionMk x₁ i ((eV i).symm w) :=
  (Iso.onePointUnionReindex eι eV hx).symm_apply_eq.mpr (by simp)

/-- Congruence isomorphism for generalized one-point unions over a fixed index type `ι`. -/
def Iso.onePointUnion {W : ι → Type*} {G₁ : ∀ i, SimpleGraph (V i)} {G₂ : ∀ i, SimpleGraph (W i)}
    {x₁ : ∀ i, V i} {x₂ : ∀ i, W i} (e : ∀ i, G₁ i ≃g G₂ i) (hx : ∀ i, e i (x₁ i) = x₂ i) :
    onePointUnion G₁ x₁ ≃g onePointUnion G₂ x₂ := Iso.onePointUnionReindex (Equiv.refl ι) e hx

@[simp, grind =] lemma Iso.onePointUnion_mk {W : ι → Type*} {G₁ : ∀ i, SimpleGraph (V i)}
    {G₂ : ∀ i, SimpleGraph (W i)} {x₁ : ∀ i, V i} {x₂ : ∀ i, W i} (e : ∀ i, G₁ i ≃g G₂ i)
    (hx : ∀ i, e i (x₁ i) = x₂ i) (i : ι) (v : V i) :
    Iso.onePointUnion e hx (onePointUnionMk x₁ i v) = onePointUnionMk x₂ i (e i v) := rfl

@[simp, grind =] lemma Iso.onePointUnion_symm_mk {W : ι → Type*} {G₁ : ∀ i, SimpleGraph (V i)}
    {G₂ : ∀ i, SimpleGraph (W i)} {x₁ : ∀ i, V i} {x₂ : ∀ i, W i} (e : ∀ i, G₁ i ≃g G₂ i)
    (hx : ∀ i, e i (x₁ i) = x₂ i) (i : ι) (w : W i) :
    (Iso.onePointUnion e hx).symm (onePointUnionMk x₂ i w) =
      onePointUnionMk x₁ i ((e i).symm w) :=
  Iso.onePointUnionReindex_symm_mk (Equiv.refl ι) e hx i w

/-- Homogeneous $n$-fold one-point power $I_x^n(G)$ of `G` at basepoint `x`. -/
abbrev onePointUnionPower {V : Type*} (n : ℕ) (G : SimpleGraph V) (x : V) :
    SimpleGraph (OnePointUnionVertex (fun _ : Fin n ↦ x)) :=
  onePointUnion (fun _ : Fin n ↦ G) (fun _ ↦ x)

/-- Canonical isomorphism `onePointUnionPower 1 G x ≃g G`. -/
def onePointUnionPowerOneIso {V : Type*} (G : SimpleGraph V) (x : V) :
    onePointUnionPower 1 G x ≃g G where
  toFun := Quotient.lift (fun p : Σ _ : Fin 1, V ↦ p.2) fun ⟨i, u⟩ ⟨j, v⟩ h ↦ by
    obtain rfl : i = j := Subsingleton.elim i j
    exact (onePointUnionSetoid_r_mk_same (fun _ : Fin 1 ↦ x) i u v).mp h
  invFun v := onePointUnionMk (fun _ : Fin 1 ↦ x) 0 v
  left_inv u := Quotient.inductionOn u fun ⟨i, _⟩ ↦ by obtain rfl : i = 0 := Fin.eq_zero i; rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    obtain ⟨i, a, rfl⟩ := exists_onePointUnionMk _ u
    obtain ⟨j, b, rfl⟩ := exists_onePointUnionMk _ v
    rw [Fin.eq_zero i, Fin.eq_zero j]
    exact (onePointUnion_adj_mk_mk (fun _ : Fin 1 ↦ G) (fun _ : Fin 1 ↦ x) 0 a b).symm

@[simp, grind =] lemma onePointUnionPowerOneIso_mk {V : Type*} (G : SimpleGraph V) (x : V)
    (i : Fin 1) (v : V) :
    onePointUnionPowerOneIso G x (onePointUnionMk (fun _ : Fin 1 ↦ x) i v) = v := rfl

@[simp, grind =] lemma onePointUnionPowerOneIso_symm_apply {V : Type*} (G : SimpleGraph V)
    (x v : V) :
    (onePointUnionPowerOneIso G x).symm v = onePointUnionMk (fun _ : Fin 1 ↦ x) 0 v := rfl

/-- Graph isomorphism invariance for homogeneous one-point powers. -/
def Iso.onePointUnionPower {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (n : ℕ) (x : V) : onePointUnionPower n G x ≃g onePointUnionPower n H (e x) :=
  Iso.onePointUnion (fun _ : Fin n ↦ e) (fun _ ↦ rfl)

lemma Iso.onePointUnionPower_def {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (n : ℕ) (x : V) :
    Iso.onePointUnionPower e n x = Iso.onePointUnion (fun _ : Fin n ↦ e) (fun _ ↦ rfl) := rfl

@[simp, grind =] lemma Iso.onePointUnionPower_mk {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (n : ℕ) (x : V) (i : Fin n) (v : V) :
    Iso.onePointUnionPower e n x (onePointUnionMk (fun _ : Fin n ↦ x) i v) =
      onePointUnionMk (fun _ : Fin n ↦ e x) i (e v) := rfl

@[simp, grind =] lemma Iso.onePointUnionPower_symm_mk {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (n : ℕ) (x : V) (i : Fin n) (w : W) :
    (Iso.onePointUnionPower e n x).symm (onePointUnionMk (fun _ : Fin n ↦ e x) i w) =
      onePointUnionMk (fun _ : Fin n ↦ x) i (e.symm w) :=
  Iso.onePointUnion_symm_mk (fun _ : Fin n ↦ e) (fun _ ↦ rfl) i w

end GeneralizedOnePointUnion

/-! ### 2. Binary One-Point Union via Induced-Subgraph Gluing -/

section BinaryOnePointUnion

universe u
variable {V₁ V₂ : Type*}

/-- Canonical singleton induced-subgraph isomorphism `{x₁} ≃g {x₂}`. -/
def onePointUnionPairIso (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x₁ : V₁) (x₂ : V₂) :
    (G₁.induce ({x₁} : Set V₁)) ≃g (G₂.induce ({x₂} : Set V₂)) where
  toFun _ := ⟨x₂, rfl⟩; invFun _ := ⟨x₁, rfl⟩
  left_inv u := Subtype.ext u.property.symm; right_inv v := Subtype.ext v.property.symm
  map_rel_iff' {u v} := ⟨fun h ↦ False.elim (G₂.loopless.irrefl _ h),
    fun h ↦ False.elim (G₁.ne_of_adj h (u.property.trans v.property.symm))⟩

@[simp, grind =] lemma onePointUnionPairIso_apply (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x₁ : V₁) (x₂ : V₂) (u : ({x₁} : Set V₁)) :
    onePointUnionPairIso G₁ G₂ x₁ x₂ u = ⟨x₂, rfl⟩ := rfl

@[simp, grind =] lemma onePointUnionPairIso_symm_apply (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x₁ : V₁) (x₂ : V₂) (v : ({x₂} : Set V₂)) :
    (onePointUnionPairIso G₁ G₂ x₁ x₂).symm v = ⟨x₁, rfl⟩ := rfl

/-- Binary one-point union of `G₁` at `x₁` and `G₂` at `x₂`, realized via `SimpleGraph.glue`. -/
abbrev onePointUnionPair (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x₁ : V₁) (x₂ : V₂) :
    SimpleGraph (GluingVertex (onePointUnionPairIso G₁ G₂ x₁ x₂)) :=
  glue (onePointUnionPairIso G₁ G₂ x₁ x₂)

/-- Descend functions `f : V₁ → γ` and `g : V₂ → γ` with `f x₁ = g x₂` to `GluingVertex`. -/
def onePointUnionPairLift {γ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x₁ : V₁} {x₂ : V₂} (f : V₁ → γ) (g : V₂ → γ) (hbase : f x₁ = g x₂) :
    GluingVertex (onePointUnionPairIso G₁ G₂ x₁ x₂) → γ :=
  Quotient.lift (fun | .inl a => f a | .inr b => g b) fun p q h ↦ by
    rcases p with a | b <;> rcases q with a' | b' <;> simp_all

@[simp, grind =] lemma onePointUnionPairLift_inl {γ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂} (f : V₁ → γ) (g : V₂ → γ) (hbase : f x₁ = g x₂)
    (a : V₁) : onePointUnionPairLift (G₁ := G₁) (G₂ := G₂) (x₁ := x₁) (x₂ := x₂) f g hbase
      (gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) a) = f a := rfl

@[simp, grind =] lemma onePointUnionPairLift_inr {γ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂} (f : V₁ → γ) (g : V₂ → γ) (hbase : f x₁ = g x₂)
    (b : V₂) : onePointUnionPairLift (G₁ := G₁) (G₂ := G₂) (x₁ := x₁) (x₂ := x₂) f g hbase
      (gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) b) = g b := rfl

lemma gluingInl_onePointUnionPair_basepoint (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x₁ : V₁) (x₂ : V₂) : gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) x₁ =
      gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) x₂ :=
  gluingInl_apply_eq_gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) ⟨x₁, rfl⟩

lemma gluingInl_onePointUnionPair_eq_gluingInr_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x₁ : V₁) (x₂ : V₂) (a : V₁) (b : V₂) : gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) a =
      gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) b ↔ a = x₁ ∧ b = x₂ := by
  simp [gluingInl_eq_gluingInr_iff, eq_comm]

lemma onePointUnionPair_adj_inl_inr_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x₁ : V₁) (x₂ : V₂) (a : V₁) (b : V₂) :
    (onePointUnionPair G₁ G₂ x₁ x₂).Adj (gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) a)
      (gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) b) ↔
      (a = x₁ ∧ G₂.Adj x₂ b) ∨ (b = x₂ ∧ G₁.Adj a x₁) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases ha : a = x₁
    · subst ha; rw [gluingInl_onePointUnionPair_basepoint, glue_adj_inr_inr] at h
      exact Or.inl ⟨rfl, h⟩
    · by_cases hb : b = x₂
      · subst hb; rw [← gluingInl_onePointUnionPair_basepoint, glue_adj_inl_inl] at h
        exact Or.inr ⟨rfl, h⟩
      · exact False.elim (not_glue_adj_inl_inr (onePointUnionPairIso G₁ G₂ x₁ x₂) ha hb h)
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · rw [gluingInl_onePointUnionPair_basepoint, glue_adj_inr_inr]; exact h
    · rw [← gluingInl_onePointUnionPair_basepoint, glue_adj_inl_inl]; exact h

lemma not_onePointUnionPair_adj_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {x₁ a : V₁} {x₂ b : V₂} (ha : a ≠ x₁) (hb : b ≠ x₂) :
    ¬ (onePointUnionPair G₁ G₂ x₁ x₂).Adj (gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) a)
      (gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) b) :=
  not_glue_adj_inl_inr (onePointUnionPairIso G₁ G₂ x₁ x₂) ha hb

/-- Open neighborhood of a non-basepoint left vertex `gluingInl _ a` (`a ≠ x₁`). -/
theorem neighborSet_onePointUnionPair_inl_ne (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {x₁ a : V₁} (x₂ : V₂) (ha : a ≠ x₁) :
    (onePointUnionPair G₁ G₂ x₁ x₂).neighborSet (gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) a) =
      gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) '' G₁.neighborSet a := by
  ext u; obtain ⟨a', rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr _ u
  · simp
  · simp only [mem_neighborSet, onePointUnionPair_adj_inl_inr_iff, ha, false_and, false_or,
      Set.mem_image]
    refine ⟨fun ⟨hb, hadj⟩ ↦ ⟨x₁, hadj, by rw [hb, gluingInl_onePointUnionPair_basepoint]⟩, ?_⟩
    rintro ⟨a', hadj, heq⟩; rw [gluingInl_onePointUnionPair_eq_gluingInr_iff] at heq
    exact ⟨heq.2, by rw [heq.1] at hadj; exact hadj⟩

/-- Open neighborhood of a non-basepoint right vertex `gluingInr _ b` (`b ≠ x₂`). -/
theorem neighborSet_onePointUnionPair_inr_ne (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x₁ : V₁) {x₂ b : V₂} (hb : b ≠ x₂) :
    (onePointUnionPair G₁ G₂ x₁ x₂).neighborSet (gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) b) =
      gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) '' G₂.neighborSet b := by
  ext u; obtain ⟨a, rfl⟩ | ⟨b', rfl⟩ := gluingVertex_eq_inl_or_inr _ u
  · simp only [mem_neighborSet, SimpleGraph.adj_comm, onePointUnionPair_adj_inl_inr_iff, hb,
      false_and, or_false, Set.mem_image]
    refine ⟨fun ⟨ha, hadj⟩ ↦ ⟨x₂, hadj.symm, by rw [ha, gluingInl_onePointUnionPair_basepoint]⟩,
      ?_⟩
    rintro ⟨b', hadj, heq⟩; rw [eq_comm, gluingInl_onePointUnionPair_eq_gluingInr_iff] at heq
    exact ⟨heq.1, by rw [heq.2] at hadj; exact hadj.symm⟩
  · simp

/-- Open neighborhood of the identified basepoint in `onePointUnionPair G₁ G₂ x₁ x₂`. -/
theorem neighborSet_onePointUnionPair_basepoint (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x₁ : V₁) (x₂ : V₂) :
    (onePointUnionPair G₁ G₂ x₁ x₂).neighborSet
      (gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) x₁) =
      (gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) '' G₁.neighborSet x₁) ∪
        (gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) '' G₂.neighborSet x₂) := by
  ext u; obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr _ u
  · simp only [mem_neighborSet, glue_adj_inl_inl, Set.mem_union, Set.mem_image, gluingInl_inj]
    refine ⟨fun h ↦ Or.inl ⟨a, h, rfl⟩, fun h ↦ ?_⟩
    rcases h with ⟨a', ha', rfl⟩ | ⟨b, hb, heq⟩
    · exact ha'
    · rw [eq_comm, gluingInl_onePointUnionPair_eq_gluingInr_iff] at heq
      exact False.elim (G₂.loopless.irrefl _ (heq.2 ▸ hb))
  · simp only [mem_neighborSet, gluingInl_onePointUnionPair_basepoint, glue_adj_inr_inr,
      Set.mem_union, Set.mem_image, gluingInr_inj]
    refine ⟨fun h ↦ Or.inr ⟨b, h, rfl⟩, fun h ↦ ?_⟩
    rcases h with ⟨a, ha, heq⟩ | ⟨b', hb', rfl⟩
    · rw [gluingInl_onePointUnionPair_eq_gluingInr_iff] at heq
      exact False.elim (G₁.loopless.irrefl _ (heq.1 ▸ ha))
    · exact hb'

lemma disjoint_neighborSet_onePointUnionPair_basepoint (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x₁ : V₁) (x₂ : V₂) :
    Disjoint (gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) '' G₁.neighborSet x₁)
      (gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) '' G₂.neighborSet x₂) := by
  rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, -, heq⟩
  rw [eq_comm, gluingInl_onePointUnionPair_eq_gluingInr_iff] at heq; exact absurd heq.1.symm ha.ne

/-- Commutativity isomorphism `onePointUnionPair G₁ G₂ x₁ x₂ ≃g onePointUnionPair G₂ G₁ x₂ x₁`. -/
def onePointUnionPairComm (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x₁ : V₁) (x₂ : V₂) :
    onePointUnionPair G₁ G₂ x₁ x₂ ≃g onePointUnionPair G₂ G₁ x₂ x₁ :=
  let φ₁ := onePointUnionPairIso G₁ G₂ x₁ x₂
  let φ₂ := onePointUnionPairIso G₂ G₁ x₂ x₁
  let toF := onePointUnionPairLift (G₁ := G₁) (G₂ := G₂) (x₁ := x₁) (x₂ := x₂)
    (gluingInr φ₂) (gluingInl φ₂) (gluingInl_onePointUnionPair_basepoint G₂ G₁ x₂ x₁).symm
  let invF := onePointUnionPairLift (G₁ := G₂) (G₂ := G₁) (x₁ := x₂) (x₂ := x₁)
    (gluingInr φ₁) (gluingInl φ₁) (gluingInl_onePointUnionPair_basepoint G₁ G₂ x₁ x₂).symm
  { toFun := toF, invFun := invF
    left_inv := fun u ↦ Quotient.inductionOn u fun p ↦ by rcases p with a | b <;> rfl
    right_inv := fun v ↦ Quotient.inductionOn v fun p ↦ by rcases p with b | a <;> rfl
    map_rel_iff' := fun {u v} ↦ by
      obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr φ₁ u <;>
        obtain ⟨a', rfl⟩ | ⟨b', rfl⟩ := gluingVertex_eq_inl_or_inr φ₁ v
      · change (onePointUnionPair G₂ G₁ x₂ x₁).Adj (gluingInr φ₂ a) (gluingInr φ₂ a') ↔
          (onePointUnionPair G₁ G₂ x₁ x₂).Adj (gluingInl φ₁ a) (gluingInl φ₁ a')
        rw [glue_adj_inr_inr, glue_adj_inl_inl]
      · change (onePointUnionPair G₂ G₁ x₂ x₁).Adj (gluingInr φ₂ a) (gluingInl φ₂ b') ↔
          (onePointUnionPair G₁ G₂ x₁ x₂).Adj (gluingInl φ₁ a) (gluingInr φ₁ b')
        rw [SimpleGraph.adj_comm, onePointUnionPair_adj_inl_inr_iff,
          onePointUnionPair_adj_inl_inr_iff]
        simp only [SimpleGraph.adj_comm]; tauto
      · change (onePointUnionPair G₂ G₁ x₂ x₁).Adj (gluingInl φ₂ b) (gluingInr φ₂ a') ↔
          (onePointUnionPair G₁ G₂ x₁ x₂).Adj (gluingInr φ₁ b) (gluingInl φ₁ a')
        rw [SimpleGraph.adj_comm (G := onePointUnionPair G₁ G₂ x₁ x₂),
          onePointUnionPair_adj_inl_inr_iff, onePointUnionPair_adj_inl_inr_iff]
        simp only [SimpleGraph.adj_comm]; tauto
      · change (onePointUnionPair G₂ G₁ x₂ x₁).Adj (gluingInl φ₂ b) (gluingInl φ₂ b') ↔
          (onePointUnionPair G₁ G₂ x₁ x₂).Adj (gluingInr φ₁ b) (gluingInr φ₁ b')
        rw [glue_adj_inl_inl, glue_adj_inr_inr] }

@[simp, grind =] lemma onePointUnionPairComm_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x₁ : V₁) (x₂ : V₂) (a : V₁) :
    onePointUnionPairComm G₁ G₂ x₁ x₂ (gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) a) =
      gluingInr (onePointUnionPairIso G₂ G₁ x₂ x₁) a := rfl

@[simp, grind =] lemma onePointUnionPairComm_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x₁ : V₁) (x₂ : V₂) (b : V₂) :
    onePointUnionPairComm G₁ G₂ x₁ x₂ (gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) b) =
      gluingInl (onePointUnionPairIso G₂ G₁ x₂ x₁) b := rfl

@[simp, grind =] lemma onePointUnionPairComm_symm_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x₁ : V₁) (x₂ : V₂) (b : V₂) :
    (onePointUnionPairComm G₁ G₂ x₁ x₂).symm (gluingInl (onePointUnionPairIso G₂ G₁ x₂ x₁) b) =
      gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) b := rfl

@[simp, grind =] lemma onePointUnionPairComm_symm_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x₁ : V₁) (x₂ : V₂) (a : V₁) :
    (onePointUnionPairComm G₁ G₂ x₁ x₂).symm (gluingInr (onePointUnionPairIso G₂ G₁ x₂ x₁) a) =
      gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) a := rfl

/-- Identification of `onePointUnionPair G₁ G₂ x₁ x₂` with `onePointUnion` on `Bool`. -/
def onePointUnionPairIsoOnePointUnion {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (x₁ : V₁) (x₂ : V₂) :
    onePointUnionPair G₁ G₂ x₁ x₂ ≃g
      onePointUnion (Bool.rec (motive := fun b ↦ SimpleGraph (Bool.rec V₁ V₂ b)) G₁ G₂)
        (Bool.rec (motive := fun b ↦ Bool.rec V₁ V₂ b) x₁ x₂) :=
  let φ := onePointUnionPairIso G₁ G₂ x₁ x₂
  let x : ∀ b : Bool, Bool.rec V₁ V₂ b := Bool.rec x₁ x₂
  let G : ∀ b : Bool, SimpleGraph (Bool.rec V₁ V₂ b) := Bool.rec G₁ G₂
  let toF := onePointUnionPairLift (G₁ := G₁) (G₂ := G₂) (x₁ := x₁) (x₂ := x₂)
    (onePointUnionMk x false) (onePointUnionMk x true) (onePointUnionMk_center_eq x false true)
  let invF : OnePointUnionVertex x → GluingVertex φ :=
    Quotient.lift
      (fun ⟨b, v⟩ ↦ match b with | false => gluingInl φ v | true => gluingInr φ v)
      fun ⟨b₁, v₁⟩ ⟨b₂, v₂⟩ h ↦ by
        change (onePointUnionSetoid x).r ⟨b₁, v₁⟩ ⟨b₂, v₂⟩ at h
        rcases b₁ <;> rcases b₂
        · rw [onePointUnionSetoid_r_mk_same] at h; rw [h]
        · rw [onePointUnionSetoid_r_mk_of_ne x (by decide)] at h
          rcases h with ⟨h1, h2⟩; rw [h1, h2]
          exact gluingInl_onePointUnionPair_basepoint G₁ G₂ x₁ x₂
        · rw [onePointUnionSetoid_r_mk_of_ne x (by decide)] at h
          rcases h with ⟨h1, h2⟩; rw [h1, h2]
          exact (gluingInl_onePointUnionPair_basepoint G₁ G₂ x₁ x₂).symm
        · rw [onePointUnionSetoid_r_mk_same] at h; rw [h]
  have h_inl_inr : ∀ (a : V₁) (b : V₂),
      (onePointUnion G x).Adj (onePointUnionMk x false a) (onePointUnionMk x true b) ↔
        (onePointUnionPair G₁ G₂ x₁ x₂).Adj (gluingInl φ a) (gluingInr φ b) := fun a b ↦ by
    rw [onePointUnionPair_adj_inl_inr_iff]
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_cases ha : a = x₁
      · rw [ha, onePointUnionMk_center_eq x false true, onePointUnion_adj_mk_mk] at h
        exact Or.inl ⟨ha, h⟩
      · by_cases hb : b = x₂
        · rw [hb, onePointUnionMk_center_eq x true false, onePointUnion_adj_mk_mk] at h
          exact Or.inr ⟨hb, h⟩
        · exact False.elim (not_onePointUnion_adj_mk_of_ne G x (by decide) ha hb h)
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · rw [onePointUnionMk_center_eq x false true, onePointUnion_adj_mk_mk]; exact h
      · rw [onePointUnionMk_center_eq x true false, onePointUnion_adj_mk_mk]; exact h
  { toFun := toF, invFun := invF
    left_inv := fun u ↦ Quotient.inductionOn u fun p ↦ by rcases p with a | b <;> rfl
    right_inv := fun w ↦ Quotient.inductionOn w fun ⟨b, v⟩ ↦ by rcases b <;> rfl
    map_rel_iff' := fun {u v} ↦ by
      obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr φ u <;>
        obtain ⟨a', rfl⟩ | ⟨b', rfl⟩ := gluingVertex_eq_inl_or_inr φ v
      · change (onePointUnion G x).Adj (onePointUnionMk x false a)
          (onePointUnionMk x false a') ↔
          (onePointUnionPair G₁ G₂ x₁ x₂).Adj (gluingInl φ a) (gluingInl φ a')
        rw [onePointUnion_adj_mk_mk, glue_adj_inl_inl]
      · change (onePointUnion G x).Adj (onePointUnionMk x false a)
          (onePointUnionMk x true b') ↔ _; exact h_inl_inr a b'
      · change (onePointUnion G x).Adj (onePointUnionMk x true b)
          (onePointUnionMk x false a') ↔ _
        rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := onePointUnionPair G₁ G₂ x₁ x₂)]
        exact h_inl_inr a' b
      · change (onePointUnion G x).Adj (onePointUnionMk x true b)
          (onePointUnionMk x true b') ↔
          (onePointUnionPair G₁ G₂ x₁ x₂).Adj (gluingInr φ b) (gluingInr φ b')
        rw [onePointUnion_adj_mk_mk, glue_adj_inr_inr] }

@[simp, grind =] lemma onePointUnionPairIsoOnePointUnion_inl {V₁ V₂ : Type u}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x₁ : V₁) (x₂ : V₂) (a : V₁) :
    onePointUnionPairIsoOnePointUnion G₁ G₂ x₁ x₂
        (gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) a) =
      onePointUnionMk (Bool.rec (motive := fun b ↦ Bool.rec V₁ V₂ b) x₁ x₂) false a := rfl

@[simp, grind =] lemma onePointUnionPairIsoOnePointUnion_inr {V₁ V₂ : Type u}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x₁ : V₁) (x₂ : V₂) (b : V₂) :
    onePointUnionPairIsoOnePointUnion G₁ G₂ x₁ x₂
        (gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) b) =
      onePointUnionMk (Bool.rec (motive := fun b ↦ Bool.rec V₁ V₂ b) x₁ x₂) true b := rfl

@[simp, grind =] lemma onePointUnionPairIsoOnePointUnion_symm_mk_false {V₁ V₂ : Type u}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x₁ : V₁) (x₂ : V₂) (a : V₁) :
    (onePointUnionPairIsoOnePointUnion G₁ G₂ x₁ x₂).symm
        (onePointUnionMk (Bool.rec (motive := fun b ↦ Bool.rec V₁ V₂ b) x₁ x₂) false a) =
      gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) a := rfl

@[simp, grind =] lemma onePointUnionPairIsoOnePointUnion_symm_mk_true {V₁ V₂ : Type u}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x₁ : V₁) (x₂ : V₂) (b : V₂) :
    (onePointUnionPairIsoOnePointUnion G₁ G₂ x₁ x₂).symm
        (onePointUnionMk (Bool.rec (motive := fun b ↦ Bool.rec V₁ V₂ b) x₁ x₂) true b) =
      gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) b := rfl

end BinaryOnePointUnion

/-! ### 3. Half-Plane Straight-Line Planar Gluing -/

section HalfPlanePlanarGluing

variable {V₁ V₂ : Type*}

/-- Descended vertex placement on `GluingVertex (onePointUnionPairIso G₁ G₂ x₁ x₂)`. -/
abbrev onePointUnionPairPlacement {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂}
    (ν₁ : V₁ → ℂ) (ν₂ : V₂ → ℂ) (h0 : ν₁ x₁ = ν₂ x₂) :
    GluingVertex (onePointUnionPairIso G₁ G₂ x₁ x₂) → ℂ :=
  onePointUnionPairLift ν₁ ν₂ h0

private lemma segment_re_neg_of_nonpos {z₁ z₂ : ℂ} (h₁ : z₁.re ≤ 0) (h₂ : z₂.re ≤ 0)
    (hlt : z₁.re < 0 ∨ z₂.re < 0) {t : unitInterval} (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    (_root_.Path.segment z₁ z₂ t).re < 0 := by
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]
  rcases hlt with hlt₁ | hlt₂ <;> nlinarith

private lemma segment_re_pos_of_nonneg {z₁ z₂ : ℂ} (h₁ : 0 ≤ z₁.re) (h₂ : 0 ≤ z₂.re)
    (hlt : 0 < z₁.re ∨ 0 < z₂.re) {t : unitInterval} (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    0 < (_root_.Path.segment z₁ z₂ t).re := by
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]
  rcases hlt with hlt₁ | hlt₂ <;> nlinarith

private lemma path_segment_map_neg (a b : ℂ) :
    (_root_.Path.segment a b).map (Homeomorph.neg ℂ).continuous =
      _root_.Path.segment (-a) (-b) := by
  ext t
  change -(_root_.Path.segment a b t) = _root_.Path.segment (-a) (-b) t
  rw [_root_.Path.segment_apply, _root_.Path.segment_apply,
    AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, smul_neg, smul_neg, neg_add]

private lemma isPlanarDrawing_neg_straightLine {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    (hD : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))) :
    G.IsPlanarDrawing (fun v ↦ -ν v)
      (fun u v _ ↦ _root_.Path.segment (-ν u) (-ν v)) := by
  have hpath : (fun ⦃u v : V⦄ (_ : G.Adj u v) ↦ _root_.Path.segment (-ν u) (-ν v)) =
      (fun ⦃u v : V⦄ (_ : G.Adj u v) ↦
        (_root_.Path.segment (ν u) (ν v)).map (Homeomorph.neg ℂ).continuous) := by
    funext u v _; exact (path_segment_map_neg (ν u) (ν v)).symm
  rw [hpath]; exact hD.map_homeomorph (Homeomorph.neg ℂ)

/-- **Half-plane straight-line planar gluing**: gluing two half-plane straight-line drawings
with `ν₁ x₁ = 0 = ν₂ x₂` and `re < 0` away from basepoints by negating `ν₂`. -/
theorem isPlanarDrawing_onePointUnionPair_of_halfPlane {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x₁ : V₁} {x₂ : V₂} {ν₁ : V₁ → ℂ} {ν₂ : V₂ → ℂ}
    (hD₁ : G₁.IsPlanarDrawing ν₁ (fun u v _ ↦ _root_.Path.segment (ν₁ u) (ν₁ v)))
    (hD₂ : G₂.IsPlanarDrawing ν₂ (fun u v _ ↦ _root_.Path.segment (ν₂ u) (ν₂ v)))
    (hx₁ : ν₁ x₁ = 0) (hx₂ : ν₂ x₂ = 0)
    (hneg₁ : ∀ u ≠ x₁, (ν₁ u).re < 0) (hneg₂ : ∀ v ≠ x₂, (ν₂ v).re < 0) :
    (onePointUnionPair G₁ G₂ x₁ x₂).IsPlanarDrawing
      (onePointUnionPairPlacement ν₁ (fun v ↦ -ν₂ v) (by simp [hx₁, hx₂]))
      (fun u v _ ↦ _root_.Path.segment
        (onePointUnionPairPlacement ν₁ (fun v ↦ -ν₂ v) (by simp [hx₁, hx₂]) u)
        (onePointUnionPairPlacement ν₁ (fun v ↦ -ν₂ v) (by simp [hx₁, hx₂]) v)) := by
  let φ := onePointUnionPairIso G₁ G₂ x₁ x₂; let ν₂' : V₂ → ℂ := fun v ↦ -ν₂ v
  have hD₂' : G₂.IsPlanarDrawing ν₂' (fun u v _ ↦ _root_.Path.segment (ν₂' u) (ν₂' v)) :=
    isPlanarDrawing_neg_straightLine hD₂
  have h0 : ν₁ x₁ = ν₂' x₂ := by simp [ν₂', hx₁, hx₂]
  let ν := onePointUnionPairPlacement (G₁ := G₁) (G₂ := G₂) (x₁ := x₁) (x₂ := x₂) ν₁ ν₂' h0
  have hre₁_le : ∀ u : V₁, (ν₁ u).re ≤ 0 := fun u ↦ by
    by_cases hu : u = x₁
    · simp [hu, hx₁]
    · exact (hneg₁ u hu).le
  have hre₂_pos : ∀ v ≠ x₂, 0 < (ν₂' v).re := fun v hv ↦ neg_pos.mpr (hneg₂ v hv)
  have hre₂_ge : ∀ v : V₂, 0 ≤ (ν₂' v).re := fun v ↦ by
    by_cases hv : v = x₂
    · simp [ν₂', hv, hx₂]
    · exact (hre₂_pos v hv).le
  have hedge₁ : ∀ {a₁ a₂ : V₁}, G₁.Adj a₁ a₂ →
      ∀ z ∈ _root_.Path.segment (ν₁ a₁) (ν₁ a₂) '' Set.Ioo (0 : unitInterval) 1, z.re < 0 := by
    rintro a₁ a₂ hadj _ ⟨t, ht, rfl⟩
    refine segment_re_neg_of_nonpos (hre₁_le a₁) (hre₁_le a₂) ?_ ht
    by_cases ha₁ : a₁ = x₁
    · exact Or.inr (hneg₁ a₂ fun ha₂ ↦ hadj.ne (ha₁.trans ha₂.symm))
    · exact Or.inl (hneg₁ a₁ ha₁)
  have hedge₂ : ∀ {b₁ b₂ : V₂}, G₂.Adj b₁ b₂ →
      ∀ z ∈ _root_.Path.segment (ν₂' b₁) (ν₂' b₂) '' Set.Ioo (0 : unitInterval) 1, 0 < z.re := by
    rintro b₁ b₂ hadj _ ⟨t, ht, rfl⟩
    refine segment_re_pos_of_nonneg (hre₂_ge b₁) (hre₂_ge b₂) ?_ ht
    by_cases hb₁ : b₁ = x₂
    · exact Or.inr (hre₂_pos b₂ fun hb₂ ↦ hadj.ne (hb₁.trans hb₂.symm))
    · exact Or.inl (hre₂_pos b₁ hb₁)
  have h_inl_inr : ∀ (a : V₁) (b : V₂),
      ν (gluingInl φ a) = ν (gluingInr φ b) → gluingInl φ a = gluingInr φ b := fun a b hpq ↦ by
    change ν₁ a = ν₂' b at hpq
    by_cases ha : a = x₁
    · rw [ha] at hpq ⊢
      rw [hD₂'.injective_vertex (hpq.symm.trans h0)]
      exact gluingInl_onePointUnionPair_basepoint G₁ G₂ x₁ x₂
    · by_cases hb : b = x₂
      · rw [hb] at hpq ⊢
        rw [hD₁.injective_vertex (hpq.trans h0.symm)]
        exact gluingInl_onePointUnionPair_basepoint G₁ G₂ x₁ x₂
      · have h1 := hneg₁ a ha; have h2 := hre₂_pos b hb
        have hre := congrArg Complex.re hpq; linarith
  have hν_inj : Function.Injective ν := fun p q hpq ↦ by
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr φ p <;>
      obtain ⟨a', rfl⟩ | ⟨b', rfl⟩ := gluingVertex_eq_inl_or_inr φ q
    · exact congrArg (gluingInl φ) (hD₁.injective_vertex hpq)
    · exact h_inl_inr a b' hpq
    · exact (h_inl_inr a' b hpq.symm).symm
    · exact congrArg (gluingInr φ) (hD₂'.injective_vertex hpq)
  refine isPlanarDrawing_iff.mpr ⟨hν_inj,
    fun u v h ↦ _root_.Path.segment_injective_of_ne (hν_inj.ne h.ne),
    fun u v _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩
  · intro u v h w hw
    rw [glue_adj_def] at h
    rcases h with ⟨a₁, a₂, rfl, rfl, hadj⟩ | ⟨b₁, b₂, rfl, rfl, hadj⟩
    · obtain ⟨c, rfl⟩ | ⟨d, rfl⟩ := gluingVertex_eq_inl_or_inr φ w
      · exact hD₁.vertex_notMem_image_Ioo hadj c hw
      · exact absurd (hedge₁ hadj _ hw) (not_lt.mpr (hre₂_ge d))
    · obtain ⟨c, rfl⟩ | ⟨d, rfl⟩ := gluingVertex_eq_inl_or_inr φ w
      · exact absurd (hedge₂ hadj _ hw) (not_lt.mpr (hre₁_le c))
      · exact hD₂'.vertex_notMem_image_Ioo hadj d hw
  · intro u v u' v' h h' hne
    rw [glue_adj_def] at h h'
    rcases h with ⟨a₁, a₂, rfl, rfl, hadj⟩ | ⟨b₁, b₂, rfl, rfl, hadj⟩ <;>
      rcases h' with ⟨a₁', a₂', rfl, rfl, hadj'⟩ | ⟨b₁', b₂', rfl, rfl, hadj'⟩
    · refine hD₁.disjoint_image_Ioo hadj hadj' fun heq ↦ hne ?_
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]
    · exact Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ (hedge₁ hadj z hz₁).not_ge (hedge₂ hadj' z hz₂).le
    · exact Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ (hedge₂ hadj z hz₁).not_ge (hedge₁ hadj' z hz₂).le
    · refine hD₂'.disjoint_image_Ioo hadj hadj' fun heq ↦ hne ?_
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]

/-- Straight-line planarity corollary for half-plane one-point gluing with negation. -/
theorem isStraightLinePlanar_onePointUnionPair_of_halfPlane {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂} {ν₁ : V₁ → ℂ} {ν₂ : V₂ → ℂ}
    (hD₁ : G₁.IsPlanarDrawing ν₁ (fun u v _ ↦ _root_.Path.segment (ν₁ u) (ν₁ v)))
    (hD₂ : G₂.IsPlanarDrawing ν₂ (fun u v _ ↦ _root_.Path.segment (ν₂ u) (ν₂ v)))
    (hx₁ : ν₁ x₁ = 0) (hx₂ : ν₂ x₂ = 0)
    (hneg₁ : ∀ u ≠ x₁, (ν₁ u).re < 0) (hneg₂ : ∀ v ≠ x₂, (ν₂ v).re < 0) :
    (onePointUnionPair G₁ G₂ x₁ x₂).IsStraightLinePlanar :=
  ⟨_, isPlanarDrawing_onePointUnionPair_of_halfPlane hD₁ hD₂ hx₁ hx₂ hneg₁ hneg₂⟩

/-- Topological planarity corollary for half-plane one-point gluing with negation. -/
theorem isTopologicallyPlanar_onePointUnionPair_of_halfPlane {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂} {ν₁ : V₁ → ℂ} {ν₂ : V₂ → ℂ}
    (hD₁ : G₁.IsPlanarDrawing ν₁ (fun u v _ ↦ _root_.Path.segment (ν₁ u) (ν₁ v)))
    (hD₂ : G₂.IsPlanarDrawing ν₂ (fun u v _ ↦ _root_.Path.segment (ν₂ u) (ν₂ v)))
    (hx₁ : ν₁ x₁ = 0) (hx₂ : ν₂ x₂ = 0)
    (hneg₁ : ∀ u ≠ x₁, (ν₁ u).re < 0) (hneg₂ : ∀ v ≠ x₂, (ν₂ v).re < 0) :
    (onePointUnionPair G₁ G₂ x₁ x₂).IsTopologicallyPlanar :=
  (isStraightLinePlanar_onePointUnionPair_of_halfPlane hD₁ hD₂ hx₁ hx₂ hneg₁
    hneg₂).isTopologicallyPlanar

private lemma isPlanarDrawing_straightLine_congr {V : Type*} {G : SimpleGraph V}
    {ν₁ ν₂ : V → ℂ} (h : ∀ v, ν₁ v = ν₂ v)
    (hD : G.IsPlanarDrawing ν₁ (fun u v _ ↦ _root_.Path.segment (ν₁ u) (ν₁ v))) :
    G.IsPlanarDrawing ν₂ (fun u v _ ↦ _root_.Path.segment (ν₂ u) (ν₂ v)) := by
  obtain rfl : ν₁ = ν₂ := funext h
  exact hD

/-- **Opposite-half-plane straight-line planar gluing**: gluing straight-line drawings lying in
`re < 0` and `0 < re` respectively. -/
theorem isPlanarDrawing_onePointUnionPair_of_oppositeHalfPlane {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂} {ν₁ : V₁ → ℂ} {ν₂ : V₂ → ℂ}
    (hD₁ : G₁.IsPlanarDrawing ν₁ (fun u v _ ↦ _root_.Path.segment (ν₁ u) (ν₁ v)))
    (hD₂ : G₂.IsPlanarDrawing ν₂ (fun u v _ ↦ _root_.Path.segment (ν₂ u) (ν₂ v)))
    (hx₁ : ν₁ x₁ = 0) (hx₂ : ν₂ x₂ = 0)
    (hneg₁ : ∀ u ≠ x₁, (ν₁ u).re < 0) (hpos₂ : ∀ v ≠ x₂, 0 < (ν₂ v).re) :
    (onePointUnionPair G₁ G₂ x₁ x₂).IsPlanarDrawing
      (onePointUnionPairPlacement ν₁ ν₂ (hx₁.trans hx₂.symm))
      (fun u v _ ↦ _root_.Path.segment
        (onePointUnionPairPlacement ν₁ ν₂ (hx₁.trans hx₂.symm) u)
        (onePointUnionPairPlacement ν₁ ν₂ (hx₁.trans hx₂.symm) v)) := by
  have hraw := isPlanarDrawing_onePointUnionPair_of_halfPlane hD₁
    (isPlanarDrawing_neg_straightLine hD₂) hx₁ (by rw [hx₂, neg_zero]) hneg₁
    (fun v hv ↦ by simp [hpos₂ v hv])
  have hpl : ∀ w, onePointUnionPairPlacement (G₁ := G₁) (G₂ := G₂) (x₁ := x₁) (x₂ := x₂)
      ν₁ (fun v ↦ -(-ν₂ v)) (by simp [hx₁, hx₂]) w =
      onePointUnionPairPlacement ν₁ ν₂ (hx₁.trans hx₂.symm) w := fun w ↦ by
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr (onePointUnionPairIso G₁ G₂ x₁ x₂) w
    · rfl
    · simp
  exact isPlanarDrawing_straightLine_congr hpl hraw

/-- Straight-line planarity corollary for opposite-half-plane one-point gluing. -/
theorem isStraightLinePlanar_onePointUnionPair_of_oppositeHalfPlane {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂} {ν₁ : V₁ → ℂ} {ν₂ : V₂ → ℂ}
    (hD₁ : G₁.IsPlanarDrawing ν₁ (fun u v _ ↦ _root_.Path.segment (ν₁ u) (ν₁ v)))
    (hD₂ : G₂.IsPlanarDrawing ν₂ (fun u v _ ↦ _root_.Path.segment (ν₂ u) (ν₂ v)))
    (hx₁ : ν₁ x₁ = 0) (hx₂ : ν₂ x₂ = 0)
    (hneg₁ : ∀ u ≠ x₁, (ν₁ u).re < 0) (hpos₂ : ∀ v ≠ x₂, 0 < (ν₂ v).re) :
    (onePointUnionPair G₁ G₂ x₁ x₂).IsStraightLinePlanar :=
  ⟨_, isPlanarDrawing_onePointUnionPair_of_oppositeHalfPlane hD₁ hD₂ hx₁ hx₂ hneg₁ hpos₂⟩

/-- Topological planarity corollary for opposite-half-plane one-point gluing. -/
theorem isTopologicallyPlanar_onePointUnionPair_of_oppositeHalfPlane {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂} {ν₁ : V₁ → ℂ} {ν₂ : V₂ → ℂ}
    (hD₁ : G₁.IsPlanarDrawing ν₁ (fun u v _ ↦ _root_.Path.segment (ν₁ u) (ν₁ v)))
    (hD₂ : G₂.IsPlanarDrawing ν₂ (fun u v _ ↦ _root_.Path.segment (ν₂ u) (ν₂ v)))
    (hx₁ : ν₁ x₁ = 0) (hx₂ : ν₂ x₂ = 0)
    (hneg₁ : ∀ u ≠ x₁, (ν₁ u).re < 0) (hpos₂ : ∀ v ≠ x₂, 0 < (ν₂ v).re) :
    (onePointUnionPair G₁ G₂ x₁ x₂).IsTopologicallyPlanar :=
  (isStraightLinePlanar_onePointUnionPair_of_oppositeHalfPlane hD₁ hD₂ hx₁ hx₂ hneg₁
    hpos₂).isTopologicallyPlanar

end HalfPlanePlanarGluing

/-! ### 4. Planar and Nontrivial Vertex-Type Witnesses -/

section BasicWitnesses

/-- Positive `[Nontrivial]` vertex-type witness for `K₂ ∪_{0~0} K₂`. -/
theorem nontrivial_onePointUnionPair_top_fin2 :
    Nontrivial (GluingVertex (onePointUnionPairIso
      (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0)) :=
  ⟨⟨gluingInl _ 0, gluingInl _ 1, fun h ↦ by simp at h⟩⟩

/-- Positive `[Nontrivial]` witness for `onePointUnionPower 3 (⊤ : SimpleGraph (Fin 2)) 0`. -/
theorem nontrivial_onePointUnionPower_three_top_fin2 :
    Nontrivial (OnePointUnionVertex (fun _ : Fin 3 ↦ (0 : Fin 2))) :=
  ⟨⟨onePointUnionMk _ 0 0, onePointUnionMk _ 0 1, by simp⟩⟩

private def k3LeftVertex : Fin 3 → ℂ
  | 0 => 0 | 1 => -1 + Complex.I | 2 => -1 - Complex.I

private lemma k3LeftVertex_re_im (i : Fin 3) :
    (k3LeftVertex i).re = (match i with | 0 => 0 | 1 => -1 | 2 => -1) ∧
      (k3LeftVertex i).im = (match i with | 0 => 0 | 1 => 1 | 2 => -1) := by
  fin_cases i <;> simp [k3LeftVertex]

private lemma injective_k3LeftVertex : Function.Injective k3LeftVertex := fun i j hij ↦ by
  have hre := (k3LeftVertex_re_im i).1.symm.trans
    ((congrArg Complex.re hij).trans (k3LeftVertex_re_im j).1)
  have him := (k3LeftVertex_re_im i).2.symm.trans
    ((congrArg Complex.im hij).trans (k3LeftVertex_re_im j).2)
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; linarith)

private lemma isPlanarDrawing_k3Left :
    (completeGraph (Fin 3)).IsPlanarDrawing k3LeftVertex
      (fun u v _ ↦ _root_.Path.segment (k3LeftVertex u) (k3LeftVertex v)) := by
  refine isPlanarDrawing_iff.mpr ⟨injective_k3LeftVertex,
    fun u v h ↦ _root_.Path.segment_injective_of_ne (injective_k3LeftVertex.ne h),
    fun u v _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩
  · intro u v h w ⟨t, ht, htw⟩
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at htw
    have hre := congrArg Complex.re htw; have him := congrArg Complex.im htw
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, (k3LeftVertex_re_im _).1,
      (k3LeftVertex_re_im _).2] at hre him
    fin_cases u <;> fin_cases v <;> first | exact h rfl | (fin_cases w <;> linarith)
  · intro u v u' v' h h' hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    have hs0 : (0 : ℝ) < (s : ℝ) := hs.1; have hs1 : (s : ℝ) < 1 := hs.2
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
    rw [_root_.Path.segment_apply, _root_.Path.segment_apply, AffineMap.lineMap_apply_module,
      AffineMap.lineMap_apply_module] at hst
    have hre := congrArg Complex.re hst; have him := congrArg Complex.im hst
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, (k3LeftVertex_re_im _).1,
      (k3LeftVertex_re_im _).2] at hre him
    fin_cases u <;> fin_cases v <;> first | exact h rfl |
      (fin_cases u' <;> fin_cases v' <;> first | exact h' rfl | exact hne (by decide) | linarith)

/-- **Nontrivial half-plane straight-line planar gluing witness** ($5$-vertex butterfly graph). -/
theorem exists_isStraightLinePlanar_onePointUnionPair_nontrivial :
    Nontrivial (GluingVertex (onePointUnionPairIso
      (completeGraph (Fin 3)) (completeGraph (Fin 3)) 0 0)) ∧
    (onePointUnionPair (completeGraph (Fin 3)) (completeGraph (Fin 3)) 0 0).IsStraightLinePlanar :=
  ⟨⟨⟨gluingInl _ 0, gluingInl _ 1, fun h ↦ by simp at h⟩⟩,
    isStraightLinePlanar_onePointUnionPair_of_halfPlane isPlanarDrawing_k3Left
      isPlanarDrawing_k3Left (by simp [k3LeftVertex]) (by simp [k3LeftVertex])
      (fun u hu ↦ by fin_cases u <;> simp [k3LeftVertex] at hu ⊢)
      (fun v hv ↦ by fin_cases v <;> simp [k3LeftVertex] at hv ⊢)⟩

end BasicWitnesses

end SimpleGraph

end

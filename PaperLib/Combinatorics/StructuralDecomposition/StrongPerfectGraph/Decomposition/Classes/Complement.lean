/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# The classes `F₁, …, F₁₁` under complementation

Most classes used in the decomposition theorem are closed under taking complements. This file proves
this for `F₅` to `F₉`, and records what membership of `Gᶜ` in `F₁₁` says about `G`. For `F₆` this
needs the fact that the double diamond is self-complementary. It also shows that skew partitions and
balanced skew partitions pass to the complement with the two sides swapped. Finally it shows that
for `K₄` the degenerate appearances are exactly those of the special degenerate form.

## Main results

* `inF6_compl`: `F₆` is closed under complements
* `inF11_compl_iff`: what `Gᶜ ∈ F₁₁` means
* `admitsBalancedSkewPartition_compl`: balanced skew partitions pass to the complement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ## Isomorphism direction -/

section Iso

variable {α β : Type*} {A : SimpleGraph α} {B : SimpleGraph β}

/-- `Nonempty (· ≃g ·)` is symmetric.  `InF1`/`InF3` store
`Nonempty (G.induce K ≃g H.lineGraph)` while `IsAppearance` stores the reverse. -/
private theorem nonempty_iso_symm : Nonempty (A ≃g B) ↔ Nonempty (B ≃g A) :=
  ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩

end Iso

section IsoExists

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The same flip, under the existential over the vertex set. -/
private theorem exists_induce_iso_comm :
    (∃ K : Set V, Nonempty (G.induce K ≃g H)) ↔ (∃ K : Set V, Nonempty (H ≃g G.induce K)) := by
  constructor
  · rintro ⟨K, hK⟩; exact ⟨K, nonempty_iso_symm.mp hK⟩
  · rintro ⟨K, hK⟩; exact ⟨K, nonempty_iso_symm.mp hK⟩

end IsoExists

/-! ## Appearances of `K₄` -/

section Appearance

/-- For `J = K₄`, a degenerate appearance is exactly a degenerate appearance of the special form
`DegenerateK4Appearance`. -/
theorem degenerateAppearance_K4_iff {W : Type*} {H : SimpleGraph W} :
    DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H ↔ DegenerateK4Appearance H := by
  constructor
  · rintro (⟨-, h⟩ | ⟨hn, -, -⟩)
    · exact h
    · exact absurd ⟨SimpleGraph.Iso.refl⟩ hn
  · intro h
    exact Or.inl ⟨⟨SimpleGraph.Iso.refl⟩, h⟩

/-- For `J = K₄`, an appearance is nondegenerate exactly when it is not of the special degenerate
form `DegenerateK4Appearance`. -/
theorem nondegenerateAppearance_K4_iff {W : Type*} {H : SimpleGraph W} :
    NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H ↔ ¬ DegenerateK4Appearance H :=
  not_congr degenerateAppearance_K4_iff

end Appearance

/-! ## The double diamond is self-complementary -/

section DoubleDiamond

variable {V : Type*} {G : SimpleGraph V}

/-- The double diamond is self-complementary, under the relabelling
`(a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄) ↦ (a₃,a₄,b₁,b₂,b₄,b₃,a₂,a₁)`. -/
private theorem doubleDiamond_self_compl {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : V}
    (h : IsDoubleDiamond Gᶜ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) :
    IsDoubleDiamond G a₃ a₄ b₁ b₂ b₄ b₃ a₂ a₁ := by
  obtain ⟨hnd, ⟨ha12, ha13, ha14, ha23, ha24, hna34⟩,
    ⟨hb12, hb13, hb14, hb23, hb24, hnb34⟩,
    ⟨hab1, hab2, hab3, hab4⟩,
    ⟨hn12, hn13, hn14, hn21, hn23, hn24, hn31, hn32, hn34, hn41, hn42, hn43⟩⟩ := h
  have edge : ∀ x y : V, x ≠ y → ¬ Gᶜ.Adj x y → G.Adj x y := by
    intro x y hne hnc
    by_contra hg
    exact hnc ((SimpleGraph.compl_adj G x y).mpr ⟨hne, hg⟩)
  have nonedge : ∀ x y : V, Gᶜ.Adj x y → ¬ G.Adj x y := by
    intro x y hc
    exact ((SimpleGraph.compl_adj G x y).mp hc).2
  -- the relabelled list is a permutation of the original one, so it has no duplicates
  have hnd' : [a₃, a₄, b₁, b₂, b₄, b₃, a₂, a₁].Nodup := by
    classical
    refine (List.Perm.nodup_iff ?_).mp hnd
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    omega
  have hne := hnd'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hne
  obtain ⟨⟨d12, d13, d14, d15, -, -, -⟩, ⟨d23, d24, -, d26, -, -⟩, ⟨-, -, -, d37, -⟩,
    ⟨-, -, -, d48⟩, ⟨d56, d57, d58⟩, ⟨d67, d68⟩, -⟩ := hne
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hnd'
  -- every two `Aᵢ`'s adjacent except `A₃A₄`
  · exact edge _ _ d12 hna34
  · exact edge _ _ d13 hn31
  · exact edge _ _ d14 hn32
  · exact edge _ _ d23 hn41
  · exact edge _ _ d24 hn42
  · exact nonedge _ _ hb12
  -- every two `Bᵢ`'s adjacent except `B₃B₄`
  · exact edge _ _ d56 fun hc => hnb34 hc.symm
  · exact edge _ _ d57 fun hc => hn24 hc.symm
  · exact edge _ _ d58 fun hc => hn14 hc.symm
  · exact edge _ _ d67 fun hc => hn23 hc.symm
  · exact edge _ _ d68 fun hc => hn13 hc.symm
  · exact nonedge _ _ ha12.symm
  -- the four edges `AᵢBᵢ`
  · exact edge _ _ d15 hn34
  · exact edge _ _ d26 hn43
  · exact edge _ _ d37 fun hc => hn21 hc.symm
  · exact edge _ _ d48 fun hc => hn12 hc.symm
  -- the twelve non-edges `AᵢBⱼ`, `i ≠ j`
  · exact nonedge _ _ hab3
  · exact nonedge _ _ ha23.symm
  · exact nonedge _ _ ha13.symm
  · exact nonedge _ _ hab4
  · exact nonedge _ _ ha24.symm
  · exact nonedge _ _ ha14.symm
  · exact nonedge _ _ hb14
  · exact nonedge _ _ hb13
  · exact nonedge _ _ hab1.symm
  · exact nonedge _ _ hb24
  · exact nonedge _ _ hb23
  · exact nonedge _ _ hab2.symm

/-- Consequently `G` contains a double diamond iff `Ḡ` does. -/
private theorem exists_isDoubleDiamond_compl :
    (∃ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : V, IsDoubleDiamond Gᶜ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) ↔
      (∃ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : V, IsDoubleDiamond G a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) := by
  constructor
  · rintro ⟨a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄, hdd⟩
    exact ⟨_, _, _, _, _, _, _, _, doubleDiamond_self_compl hdd⟩
  · rintro ⟨a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄, hdd⟩
    have hdd' : IsDoubleDiamond Gᶜᶜ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ := by rwa [compl_compl]
    exact ⟨_, _, _, _, _, _, _, _, doubleDiamond_self_compl hdd'⟩

end DoubleDiamond

/-! ## Complement closure of the classes -/

section Classes

variable {V : Type*} {G : SimpleGraph V}

/-- `Gᶜ` is in `F₃` if and only if `G` is in `F₃`. -/
private theorem inF3_compl : InF3 Gᶜ ↔ InF3 G := by
  simp only [InF3, compl_compl, PaperLib.SimpleGraph.isBerge_compl_iff]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨hb, fun n H hs => ⟨(h n H hs).2, (h n H hs).1⟩⟩
  · rintro ⟨hb, h⟩
    exact ⟨hb, fun n H hs => ⟨(h n H hs).2, (h n H hs).1⟩⟩

/-- An even prism is long. Its first path joins `a 0` to `b 0`, which are different, so its
length is at least one. The length is even, so it is at least two. -/
theorem isLongPrism_of_isEvenPrism {a b : Fin 3 → V} {R₁ R₂ R₃ : List V}
    (h : IsEvenPrism G a b R₁ R₂ R₃) :
    IsLongPrism G a b R₁ R₂ R₃ := by
  refine ⟨h.1, Or.inl ?_⟩
  have h1 := one_le_pathLength_of_ne h.formPrism.isPathFrom₁ (h.formPrism.a_ne_b 0 0)
  obtain ⟨k, hk⟩ := h.2.1
  omega

/-- `Gᶜ` is in `F₅` if and only if `G` is in `F₅`. -/
theorem inF5_compl : InF5 Gᶜ ↔ InF5 G := by
  simp only [InF5, InF4, compl_compl, inF3_compl]
  constructor <;> rintro ⟨⟨h3, -⟩, hl, hlc⟩ <;>
    exact ⟨⟨h3, fun ⟨a, b, R₁, R₂, R₃, he⟩ =>
      hlc ⟨a, b, R₁, R₂, R₃, isLongPrism_of_isEvenPrism he⟩⟩, hlc, hl⟩

/-- `Gᶜ` is in `F₆` if and only if `G` is in `F₆`. This holds because the double diamond is
self-complementary. -/
theorem inF6_compl : InF6 Gᶜ ↔ InF6 G := by
  simp only [InF6, inF5_compl, exists_isDoubleDiamond_compl]

/-- `Gᶜ` is in `F₇` if and only if `G` is in `F₇`. -/
theorem inF7_compl : InF7 Gᶜ ↔ InF7 G := by
  simp only [InF7, compl_compl, inF6_compl]
  constructor <;> rintro ⟨x, y, z⟩ <;> exact ⟨x, z, y⟩

/-- `Gᶜ` is in `F₈` if and only if `G` is in `F₈`. -/
theorem inF8_compl : InF8 Gᶜ ↔ InF8 G := by
  simp only [InF8, compl_compl, inF7_compl]
  constructor <;> rintro ⟨x, y, z⟩ <;> exact ⟨x, z, y⟩

/-- `Gᶜ` is in `F₉` if and only if `G` is in `F₉`. -/
theorem inF9_compl : InF9 Gᶜ ↔ InF9 G := by
  simp only [InF9, compl_compl, inF8_compl]
  constructor <;> rintro ⟨x, y, z⟩ <;> exact ⟨x, z, y⟩

private theorem inF10_compl : InF10 Gᶜ ↔ InF10 G := by
  simp only [InF10, compl_compl, inF9_compl]
  constructor <;> rintro ⟨x, y, z⟩ <;> exact ⟨x, z, y⟩

/-- `InF11` is **not** complement-closed; this records exactly what `InF11 Gᶜ` says
in terms of `G`.  The missing content is the second conjunct: `InF11 G` bounds the
*antiholes* of `G`, `InF11 Gᶜ` bounds its *holes*. -/
theorem inF11_compl_iff :
    InF11 Gᶜ ↔ (InF10 G ∧ ∀ c : List V, IsHoleList G c → c.length = 4) := by
  simp only [InF11, IsAntiholeList, compl_compl, inF10_compl]

end Classes

/-! ## Complementation of the balanced skew partition -/

section Skew

variable {V : Type*} {G : SimpleGraph V} {A B : Set V}

/-- The two clauses of `Balanced` swap under complementation.  (`Balanced` has to be
written out in full: the root namespace has a different `Balanced`, for balanced sets
in a seminormed ring.) -/
theorem balanced_compl :
    Balanced Gᶜ B A ↔
        Balanced G A B := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro u v q hu hv hadj hq hint
      rcases eq_or_ne u v with rfl | hne
      · exact not_odd_pathLength_of_ends_eq hq
      · exact h2 u v q hu hv ((SimpleGraph.compl_adj G u v).mpr ⟨hne, hadj⟩)
          (isAntipathFrom_compl.mpr hq) hint
    · intro u v q hu hv hadj hq hint
      exact h1 u v q hu hv (fun hc => ((SimpleGraph.compl_adj G u v).mp hc).2 hadj) hq hint
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro u v q hu hv hadj hq hint
      rcases eq_or_ne u v with rfl | hne
      · exact not_odd_pathLength_of_ends_eq hq
      · refine h2 u v q hu hv ?_ hq hint
        by_contra hg
        exact hadj ((SimpleGraph.compl_adj G u v).mpr ⟨hne, hg⟩)
    · intro u v q hu hv hadj hq hint
      exact h1 u v q hu hv ((SimpleGraph.compl_adj G u v).mp hadj).2
        (isAntipathFrom_compl.mp hq) hint

/-- A skew partition of `Ḡ` is a skew partition of `G` with the two sides swapped. -/
theorem isSkewPartition_compl : IsSkewPartition Gᶜ B A ↔ IsSkewPartition G A B := by
  simp only [IsSkewPartition, AnticonnectedSet, compl_compl]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by rw [Set.union_comm]; exact h1, h2.symm, h4, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by rw [Set.union_comm]; exact h1, h2.symm, h4, h3⟩

private theorem isBalancedSkewPartition_compl :
    IsBalancedSkewPartition Gᶜ B A ↔ IsBalancedSkewPartition G A B :=
  and_congr isSkewPartition_compl balanced_compl

/-- `Gᶜ` admits a balanced skew partition if and only if `G` does. -/
theorem admitsBalancedSkewPartition_compl :
    AdmitsBalancedSkewPartition Gᶜ ↔ AdmitsBalancedSkewPartition G := by
  constructor
  · rintro ⟨X, Y, h⟩
    exact ⟨Y, X, isBalancedSkewPartition_compl.mp h⟩
  · rintro ⟨X, Y, h⟩
    exact ⟨Y, X, isBalancedSkewPartition_compl.mpr h⟩

end Skew

/-- A proper homogeneous pair in `K` is also a proper homogeneous pair in `Kᶜ`. -/
theorem isProperHomogeneousPair_compl {W : Type*} {K : SimpleGraph W}
    {A B : Set W} (h : IsProperHomogeneousPair K A B) :
    IsProperHomogeneousPair Kᶜ A B := by
  obtain ⟨hdisj, hAne, hBne, hUA, hUB, h11, h12, h21, h22⟩ := h
  have hVC : ∀ (S : Set W) (v : W),
      VertexComplete Kᶜ v S ↔ (v ∉ S ∧ VertexAnticomplete K v S) := by
    intro S v
    constructor
    · intro hv
      exact ⟨fun hvS => ((SimpleGraph.compl_adj K v v).mp (hv v hvS)).1 rfl,
        fun x hx hadj => ((SimpleGraph.compl_adj K v x).mp (hv x hx)).2 hadj⟩
    · rintro ⟨hvS, hv⟩ x hx
      exact (SimpleGraph.compl_adj K v x).mpr ⟨by rintro rfl; exact hvS hx, hv x hx⟩
  have hVA2 : ∀ (S : Set W) (v : W),
      (v ∉ S ∧ VertexAnticomplete Kᶜ v S) ↔ VertexComplete K v S := by
    intro S v
    constructor
    · rintro ⟨hvS, hv⟩ x hx
      by_contra hadj
      exact hv x hx ((SimpleGraph.compl_adj K v x).mpr
        ⟨by rintro rfl; exact hvS hx, hadj⟩)
    · intro hv
      refine ⟨fun hvS => K.irrefl (hv v hvS), fun x hx hadj => ?_⟩
      exact ((SimpleGraph.compl_adj K v x).mp hadj).2 (hv x hx)
  have hVAc : ∀ (S : Set W) (v : W),
      VertexComplete K v S → VertexAnticomplete Kᶜ v S :=
    fun S v hv x hx hadj => ((SimpleGraph.compl_adj K v x).mp hadj).2 (hv x hx)
  have houtA : ∀ v : W, VertexComplete K v A → v ∉ A ∪ B := by
    intro v hv
    have hmem : v ∈ ({w : W | VertexComplete K w A} ∪
        {w : W | w ∉ A ∧ VertexAnticomplete K w A}) := Or.inl hv
    rw [hUA] at hmem
    exact hmem
  have houtB : ∀ v : W, VertexComplete K v B → v ∉ A ∪ B := by
    intro v hv
    have hmem : v ∈ ({w : W | VertexComplete K w B} ∪
        {w : W | w ∉ B ∧ VertexAnticomplete K w B}) := Or.inl hv
    rw [hUB] at hmem
    exact hmem
  have hout : ∀ v : W, VertexAnticomplete K v A →
      VertexAnticomplete K v B → v ∉ A ∪ B := by
    intro v hvA hvB hmem
    rcases hmem with hA | hB
    · have h' : v ∈ ({w : W | VertexComplete K w B} ∪
          {w : W | w ∉ B ∧ VertexAnticomplete K w B}) :=
        Or.inr ⟨Set.disjoint_left.mp hdisj hA, hvB⟩
      rw [hUB] at h'
      exact h' (Or.inl hA)
    · have h' : v ∈ ({w : W | VertexComplete K w A} ∪
          {w : W | w ∉ A ∧ VertexAnticomplete K w A}) :=
        Or.inr ⟨Set.disjoint_right.mp hdisj hB, hvA⟩
      rw [hUA] at h'
      exact h' (Or.inr hB)
  refine ⟨hdisj, hAne, hBne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : {v : W | VertexComplete Kᶜ v A}
        = {v : W | v ∉ A ∧ VertexAnticomplete K v A} := by
      ext v; simp only [Set.mem_ofPred_eq]; exact hVC A v
    have e2 : {v : W | v ∉ A ∧ VertexAnticomplete Kᶜ v A}
        = {v : W | VertexComplete K v A} := by
      ext v; simp only [Set.mem_ofPred_eq]; exact hVA2 A v
    rw [e1, e2, Set.union_comm]
    exact hUA
  · have e1 : {v : W | VertexComplete Kᶜ v B}
        = {v : W | v ∉ B ∧ VertexAnticomplete K v B} := by
      ext v; simp only [Set.mem_ofPred_eq]; exact hVC B v
    have e2 : {v : W | v ∉ B ∧ VertexAnticomplete Kᶜ v B}
        = {v : W | VertexComplete K v B} := by
      ext v; simp only [Set.mem_ofPred_eq]; exact hVA2 B v
    rw [e1, e2, Set.union_comm]
    exact hUB
  · obtain ⟨w, hwA, hwB⟩ := h22
    have hw := hout w hwA hwB
    exact ⟨w, (hVC A w).mpr ⟨fun hc => hw (Or.inl hc), hwA⟩,
      (hVC B w).mpr ⟨fun hc => hw (Or.inr hc), hwB⟩⟩
  · obtain ⟨w, hwA, hwB⟩ := h21
    have hw := houtB w hwB
    exact ⟨w, (hVC A w).mpr ⟨fun hc => hw (Or.inl hc), hwA⟩, hVAc B w hwB⟩
  · obtain ⟨w, hwA, hwB⟩ := h12
    have hw := houtA w hwA
    exact ⟨w, hVAc A w hwA, (hVC B w).mpr ⟨fun hc => hw (Or.inr hc), hwB⟩⟩
  · obtain ⟨w, hwA, hwB⟩ := h11
    exact ⟨w, hVAc A w hwA, hVAc B w hwB⟩

end PaperLib.PerfectGraph

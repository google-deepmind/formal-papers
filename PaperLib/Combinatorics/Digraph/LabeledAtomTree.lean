module

public import PaperLib.Combinatorics.Digraph.ForestRefinement

/-!
# Strict Convexity, Labeled Forest Atoms, and Induced Entering Trees

This module develops the subset-algebra, weight-measure, and induced-tree structure of minimal
`k`-component entering forests under `WeightedDigraph.IsStrictConvexAt W k`
(`φ^{k-1} - φ^k > φ^k - φ^{k+1}`).

## References

* Vasily Buslov, *When a forest, narrowed to an atom of subset algebra, turns out to be a tree*,
  arXiv:2501.19068 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Relation

namespace Digraph
variable {V : Type*}

/-- Number of directed arcs of `G` outgoing from vertices in `S : Set V`. -/
noncomputable def setArcCount (G : Digraph V) (S : Set V) : ℕ :=
  {p : V × V | p.1 ∈ S ∧ G.Adj p.1 p.2}.ncard

lemma setArcCount_def (G : Digraph V) (S : Set V) :
    G.setArcCount S = {p : V × V | p.1 ∈ S ∧ G.Adj p.1 p.2}.ncard := by rfl

/-- In a finite entering forest `F`, `F.setArcCount S + (F.inForestRoots ∩ S).ncard = S.ncard`. -/
theorem IsInForest.setArcCount_add_roots_inter_eq_ncard [Finite V] {F : Digraph V}
    (hF : F.IsInForest) (S : Set V) :
    F.setArcCount S + (F.inForestRoots ∩ S).ncard = S.ncard := by
  let A : Set (V × V) := {p : V × V | p.1 ∈ S ∧ F.Adj p.1 p.2}
  have hinj : Set.InjOn Prod.fst A := by
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (rfl : u₁ = u₂); exact Prod.ext rfl (hF.eq_of_adj_left h₁.2 h₂.2)
  have himg : Prod.fst '' A = S \ F.inForestRoots := by
    ext u; simp only [A, Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Set.mem_sdiff,
      mem_inForestRoots_iff, isSink_iff, not_forall, not_not]
    exact ⟨fun ⟨a, b, ⟨ha, hab⟩, hau⟩ ↦ ⟨hau ▸ ha, b, hau ▸ hab⟩,
      fun ⟨huS, b, hub⟩ ↦ ⟨u, b, ⟨huS, hub⟩, rfl⟩⟩
  have hpart : (S \ F.inForestRoots) ∪ (F.inForestRoots ∩ S) = S := by
    ext u; by_cases hu : u ∈ F.inForestRoots <;> simp [hu]
  have hdisj : Disjoint (S \ F.inForestRoots) (F.inForestRoots ∩ S) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.1
  rw [setArcCount_def, ← (Set.ncard_image_iff (Set.toFinite _)).mpr hinj, himg,
    ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hpart]

end Digraph

namespace WeightedDigraph
variable {V : Type*}

private lemma two_mul_lt_offset_of_seq {f : ℕ → ℝ} {k m : ℕ} (hm : 1 ≤ m) (hmk : m < k)
    (hconv : ∀ j, k - m < j → j < k + m → 2 * f j ≤ f (j - 1) + f (j + 1))
    (hstrict : 2 * f k < f (k - 1) + f (k + 1)) : 2 * f k < f (k - m) + f (k + m) := by
  have hleft : ∀ i < m, f (k - 1) - f k ≤ f (k - i - 1) - f (k - i) := fun i hi ↦ by
    induction i with
    | zero => simp
    | succ n ih =>
      have h1 := ih (Nat.lt_of_succ_lt hi); have h2 := hconv (k - n - 1) (by omega) (by omega)
      rw [show k - n - 1 + 1 = k - n by omega] at h2
      rw [show k - (n + 1) - 1 = k - n - 1 - 1 by omega, show k - (n + 1) = k - n - 1 by omega]
      linarith
  have hright : ∀ i < m, f (k + i) - f (k + i + 1) ≤ f k - f (k + 1) := fun i hi ↦ by
    induction i with
    | zero => simp
    | succ n ih =>
      have h1 := ih (Nat.lt_of_succ_lt hi); have h2 := hconv (k + n + 1) (by omega) (by omega)
      rw [show k + n + 1 - 1 = k + n by omega] at h2
      rw [show k + (n + 1) = k + n + 1 by omega]; linarith
  have hmain : ∀ i, 1 ≤ i → i ≤ m → 2 * f k < f (k - i) + f (k + i) := fun i hi1 him ↦ by
    induction i with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hnpos
      · simpa using hstrict
      · have hprev := ih hnpos (Nat.le_of_succ_le him)
        have hl := hleft n (Nat.lt_of_succ_le him); have hr := hright n (Nat.lt_of_succ_le him)
        rw [show k - (n + 1) = k - n - 1 by omega, show k + (n + 1) = k + n + 1 by omega]; linarith
  exact hmain m hm le_rfl

private lemma roots_inter_le_of_arcReplace_isInForest [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {F G : Digraph V} (hF : F ∈ W.minKInForests k)
    (hG : G ∈ W.minKInForests k) {D : Set V} (hFG : (F.arcReplace G D).IsInForest)
    (hGF : (G.arcReplace F D).IsInForest) :
    (G.inForestRoots ∩ D).ncard ≤ (F.inForestRoots ∩ D).ncard := by
  by_contra hlt; push Not at hlt
  set a := (F.inForestRoots ∩ D).ncard; set b := (G.inForestRoots ∩ D).ncard; set m := b - a
  obtain ⟨r₀, _⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < b)
  have _ : Nonempty V := ⟨r₀⟩
  have hFcnt := W.inForestRootCount_of_mem_minKInForests hF
  have hGcnt := W.inForestRootCount_of_mem_minKInForests hG
  have hQpos := Digraph.inForestRootCount_pos_of_nonempty hGF
  have hQrel := Digraph.inForestRootCount_arcReplace_add_inter G F D
  have hPrel := Digraph.inForestRootCount_arcReplace_add_inter F G D
  have hF' := W.mem_minKInForests_iff.mp hF
  have hG' := W.mem_minKInForests_iff.mp hG
  have hF_le : F ≤ W.graph := (Digraph.mem_kInForests_iff.mp hF'.1).1
  have hG_le : G ≤ W.graph := (Digraph.mem_kInForests_iff.mp hG'.1).1
  have hPin : F.arcReplace G D ∈ W.graph.kInForests (k + m) :=
    Digraph.mem_kInForests_iff.mpr ⟨Digraph.arcReplace_le hF_le hG_le D, hFG, by omega⟩
  have hQin : G.arcReplace F D ∈ W.graph.kInForests (k - m) :=
    Digraph.mem_kInForests_iff.mpr ⟨Digraph.arcReplace_le hG_le hF_le D, hGF, by omega⟩
  have hkm_ne := W.exists_mem_minKInForests_of_nonempty ⟨_, hQin⟩
  have hkp_le : k + m ≤ Nat.card V :=
    (Digraph.mem_kInForests_iff.mp hPin).2.2 ▸ Digraph.inForestRootCount_le_card _
  have hall_ne : ∀ j, k - m ≤ j → j ≤ k + m → (W.minKInForests j).Nonempty := fun j hj1 hj2 ↦
    W.exists_mem_minKInForests_of_le hj1 hkm_ne (hj2.trans hkp_le)
  let f : ℕ → ℝ := fun j ↦ (W.minForestWeight j).toReal
  have hf_eq : ∀ j, k - m ≤ j → j ≤ k + m → W.minForestWeight j = (f j : EReal) := fun j h1 h2 ↦ by
    obtain ⟨H, hH⟩ := hall_ne j h1 h2; simp [f, ← (W.mem_minKInForests_iff.mp hH).2]
  have hconv : ∀ j, k - m < j → j < k + m → 2 * f j ≤ f (j - 1) + f (j + 1) := fun j hj1 hj2 ↦ by
    have hle := W.two_mul_minForestWeight_le_add (by omega : 1 ≤ j)
    have h2 : (2 : EReal) = ((2 : ℝ) : EReal) := rfl
    rw [hf_eq j (by omega) (by omega), hf_eq (j - 1) (by omega) (by omega),
      hf_eq (j + 1) (by omega) (by omega), h2, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle; exact hle
  obtain ⟨H1, hH1⟩ := hall_ne (k - 1) (by omega) (by omega)
  obtain ⟨H2, hH2⟩ := hall_ne (k + 1) (by omega) (by omega)
  have hstr_f : 2 * f k < f (k - 1) + f (k + 1) := by
    simpa [f, ← (W.mem_minKInForests_iff.mp hH1).2, ← hF'.2,
      ← (W.mem_minKInForests_iff.mp hH2).2] using
      W.two_mul_lt_weight_add_of_isStrictConvexAt hstrict hH1 hF hH2
  have hoff := two_mul_lt_offset_of_seq (by omega : 1 ≤ m) (by omega : m < k) hconv hstr_f
  have hfk : f k = W.totalWeight F := by simp [f, ← hF'.2]
  have hQle : f (k - m) ≤ W.totalWeight (G.arcReplace F D) :=
    EReal.coe_le_coe_iff.mp (hf_eq (k - m) le_rfl (by omega) ▸ W.minForestWeight_le_of_mem hQin)
  have hPle : f (k + m) ≤ W.totalWeight (F.arcReplace G D) :=
    EReal.coe_le_coe_iff.mp (hf_eq (k + m) (by omega) le_rfl ▸ W.minForestWeight_le_of_mem hPin)
  have hsum := W.totalWeight_arcReplace_add F G D
  have hFG_wt : W.totalWeight G = W.totalWeight F :=
    EReal.coe_eq_coe_iff.mp (hG'.2.trans hF'.2.symm)
  linarith

/-- **Strict-convexity dual arc-replacement conservation**: when both `F.arcReplace G D` and
`G.arcReplace F D` are entering forests for `F, G ∈ W.minKInForests k`, root counts and weights on
`D` agree and both replacements belong to `W.minKInForests k`. -/
theorem roots_inter_ncard_eq_of_arcReplace_isInForest [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {F G : Digraph V} (hF : F ∈ W.minKInForests k)
    (hG : G ∈ W.minKInForests k) {D : Set V} (hFG : (F.arcReplace G D).IsInForest)
    (hGF : (G.arcReplace F D).IsInForest) :
    (F.inForestRoots ∩ D).ncard = (G.inForestRoots ∩ D).ncard ∧
      F.arcReplace G D ∈ W.minKInForests k ∧
      G.arcReplace F D ∈ W.minKInForests k ∧ W.setWeight F D = W.setWeight G D := by
  have hroots : (F.inForestRoots ∩ D).ncard = (G.inForestRoots ∩ D).ncard :=
    le_antisymm (roots_inter_le_of_arcReplace_isInForest hstrict hG hF hGF hFG)
      (roots_inter_le_of_arcReplace_isInForest hstrict hF hG hFG hGF)
  obtain ⟨hFG_min, hGF_min⟩ := W.arcReplace_mem_minKInForests_of_eq hF hG hFG hGF hroots
  have htot : W.totalWeight (F.arcReplace G D) = W.totalWeight F :=
    EReal.coe_eq_coe_iff.mp
      ((W.mem_minKInForests_iff.mp hFG_min).2.trans (W.mem_minKInForests_iff.mp hF).2.symm)
  rw [W.totalWeight_eq_setWeight_add_compl (F.arcReplace G D) D,
    W.totalWeight_eq_setWeight_add_compl F D, W.setWeight_arcReplace_of_subset F G (fun _ h ↦ h),
    W.setWeight_arcReplace_compl F G D] at htot
  exact ⟨hroots, hFG_min, hGF_min, by linarith⟩

private lemma eq_of_root_mem_inSubtreeVerts [Finite V] {F : Digraph V} (hF : F.IsInForest)
    {r q : V} (hr : r ∈ F.inForestRoots) (hq : q ∈ F.inForestRoots)
    (hqr : q ∈ F.inSubtreeVerts r) : q = r := by
  have h := (hF.mem_inSubtreeVerts_iff_inForestRoot_eq hr q).mp hqr
  rwa [hF.inForestRoot_of_isSink (Digraph.mem_inForestRoots_iff.mp hq)] at h

private lemma roots_inter_subset_component_eq_singleton [Finite V] {F : Digraph V}
    (hF : F.IsInForest) {r : V} (hr : r ∈ F.inForestRoots) {D : Set V}
    (hrD : r ∈ D) (hsub : D ⊆ F.inSubtreeVerts r) : F.inForestRoots ∩ D = {r} := by
  ext q; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hqF, hqD⟩ ↦ eq_of_root_mem_inSubtreeVerts hF hr hqF (hsub hqD),
    fun h ↦ ⟨h ▸ hr, h ▸ hrD⟩⟩

private lemma atom_eq_atomThrough {F_set : Set (Digraph V)} {E : Set V}
    (hE : E ∈ Digraph.forestAtoms F_set) {x : V} (hxE : x ∈ E) :
    E = SetAlgebra.atomThrough (Digraph.forestGenerators F_set) x := by
  rw [Digraph.forestAtoms_def, SetAlgebra.mem_setAlgebraAtoms_iff] at hE
  obtain ⟨_, rfl⟩ := hE; exact SetAlgebra.atomThrough_eq_of_mem hxE

private lemma atom_subset_of_mem_gen {F_set : Set (Digraph V)} {E S : Set V}
    (hE : E ∈ Digraph.forestAtoms F_set) {x : V} (hxE : x ∈ E)
    (hS : S ∈ Digraph.forestGenerators F_set) (hxS : x ∈ S) : E ⊆ S :=
  atom_eq_atomThrough hE hxE ▸
    SetAlgebra.atomThrough_subset_of_mem (SetAlgebra.subset_setAlgebra _ hS) hxS

private lemma root_mem_inSubtreeVerts_symm [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {F G : Digraph V} (hF : F ∈ W.minKInForests k)
    (hG : G ∈ W.minKInForests k) {r s : V} (hr : r ∈ F.inForestRoots) (hs : s ∈ G.inForestRoots)
    (hrs : r ∈ G.inSubtreeVerts s) : s ∈ F.inSubtreeVerts r := by
  have hF_in := W.isInForest_of_mem_minKInForests hF
  have hG_in := W.isInForest_of_mem_minKInForests hG
  let D := F.inSubtreeVerts r ∩ G.inSubtreeVerts s
  obtain ⟨hFG, hGF⟩ := hF_in.arcReplace_of_inter_components hG_in hr hs
  obtain ⟨hroots, -, -, -⟩ := W.roots_inter_ncard_eq_of_arcReplace_isInForest hstrict hF hG hFG hGF
  rw [roots_inter_subset_component_eq_singleton (D := D) hF_in hr
    ⟨Digraph.self_mem_inSubtreeVerts F r, hrs⟩
    Set.inter_subset_left, Set.ncard_singleton] at hroots
  obtain ⟨q, hqGD⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by rw [← hroots]; exact Nat.one_pos)
  exact (eq_of_root_mem_inSubtreeVerts hG_in hs hqGD.1 hqGD.2.2 ▸ hqGD.2).1

private lemma root_mem_inSubtreeVerts_trans [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {F G H : Digraph V}
    (hF : F ∈ W.minKInForests k) (hG : G ∈ W.minKInForests k) (hH : H ∈ W.minKInForests k)
    {r s t : V} (hr : r ∈ F.inForestRoots) (hs : s ∈ G.inForestRoots) (ht : t ∈ H.inForestRoots)
    (hrs : r ∈ G.inSubtreeVerts s) (hrt : r ∈ H.inSubtreeVerts t) : s ∈ H.inSubtreeVerts t := by
  have hF_in := W.isInForest_of_mem_minKInForests hF
  have hG_in := W.isInForest_of_mem_minKInForests hG
  have hsr := root_mem_inSubtreeVerts_symm hstrict hF hG hr hs hrs
  let D := F.inSubtreeVerts r ∩ G.inSubtreeVerts s
  obtain ⟨hFG, hGF⟩ := hF_in.arcReplace_of_inter_components hG_in hr hs
  obtain ⟨-, hP_min, -, -⟩ := W.roots_inter_ncard_eq_of_arcReplace_isInForest hstrict hF hG hFG hGF
  let P := F.arcReplace G D
  have hP_in := W.isInForest_of_mem_minKInForests hP_min
  have hFD := roots_inter_subset_component_eq_singleton (D := D) hF_in hr
    ⟨Digraph.self_mem_inSubtreeVerts F r, hrs⟩ Set.inter_subset_left
  have hGD := roots_inter_subset_component_eq_singleton (D := D) hG_in hs
    ⟨hsr, Digraph.self_mem_inSubtreeVerts G s⟩ Set.inter_subset_right
  let p := P.inForestRoot t
  have hpP : p ∈ P.inForestRoots := Digraph.mem_inForestRoots_iff.mpr (hP_in.inForestRoot_isSink t)
  have htp : t ∈ P.inSubtreeVerts p :=
    Digraph.mem_inSubtreeVerts_iff.mpr (hP_in.reflTransGen_inForestRoot t)
  have hp' : p ∈ (D ∩ G.inForestRoots) ∪ (Dᶜ ∩ F.inForestRoots) := by
    rwa [← Digraph.arcReplace_inForestRoots F G D]
  rcases hp' with hpG | hpF
  · rw [Set.inter_comm, hGD, Set.mem_singleton_iff] at hpG; rw [hpG] at hpP htp
    exact root_mem_inSubtreeVerts_symm hstrict hH hP_min ht hpP htp
  · have hpne : p ≠ r := fun hpeq ↦ hpF.1 (hFD.symm.subset (Set.mem_singleton_iff.mpr hpeq)).2
    have hdisj := hF_in.pairwiseDisjoint_inSubtreeVerts hr hpF.2 hpne.symm
    exact False.elim (Set.disjoint_left.mp hdisj
      (root_mem_inSubtreeVerts_symm hstrict hF hH hr ht hrt)
      (root_mem_inSubtreeVerts_symm hstrict hF hH hpF.2 ht
        (root_mem_inSubtreeVerts_symm hstrict hH hP_min ht hpP htp)))

/-- Every labeled atom contains a unique root of each `F ∈ W.minKInForests k`. -/
theorem roots_inter_labeledAtom_ncard_eq_one [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {M : Set V}
    (hM : M ∈ Digraph.labeledForestAtoms (W.minKInForests k)) {F : Digraph V}
    (hF : F ∈ W.minKInForests k) : (F.inForestRoots ∩ M).ncard = 1 := by
  rw [Digraph.mem_labeledForestAtoms_iff, Digraph.isLabeledAtom_def] at hM
  obtain ⟨hM_atom, G, hG, s, hsG, hsM⟩ := hM
  have hF_in := W.isInForest_of_mem_minKInForests hF
  let r := F.inForestRoot s
  have hr : r ∈ F.inForestRoots := Digraph.mem_inForestRoots_iff.mpr (hF_in.inForestRoot_isSink s)
  have hsr : s ∈ F.inSubtreeVerts r :=
    Digraph.mem_inSubtreeVerts_iff.mpr (hF_in.reflTransGen_inForestRoot s)
  have hrs := root_mem_inSubtreeVerts_symm hstrict hG hF hsG hr hsr
  have hsame : SetAlgebra.sameMembership (Digraph.forestGenerators (W.minKInForests k)) s r := by
    rw [SetAlgebra.sameMembership_def]
    intro _ hS
    obtain ⟨H, hH, t, ht, rfl⟩ := Digraph.mem_forestGenerators_iff.mp hS
    exact ⟨root_mem_inSubtreeVerts_trans hstrict hG hF hH hsG hr ht hsr,
      root_mem_inSubtreeVerts_trans hstrict hF hG hH hr hsG ht hrs⟩
  have hrM : r ∈ M := atom_eq_atomThrough hM_atom hsM ▸
    SetAlgebra.mem_atomThrough_iff_sameMembership.mpr hsame
  rw [roots_inter_subset_component_eq_singleton hF_in hr hrM
    (atom_subset_of_mem_gen hM_atom hrM (Digraph.mem_forestGenerators_iff.mpr ⟨F, hF, r, hr, rfl⟩)
      (Digraph.self_mem_inSubtreeVerts F r)), Set.ncard_singleton]

private lemma exists_root_of_mem_labeledAtom [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {M : Set V}
    (hM : M ∈ Digraph.labeledForestAtoms (W.minKInForests k)) {F : Digraph V}
    (hF : F ∈ W.minKInForests k) : ∃ r ∈ F.inForestRoots, r ∈ M ∧ F.inForestRoots ∩ M = {r} := by
  obtain ⟨r, hr⟩ := Set.ncard_eq_one.mp (W.roots_inter_labeledAtom_ncard_eq_one hstrict hM hF)
  have hmem : r ∈ F.inForestRoots ∩ M := hr.symm.subset (Set.mem_singleton r)
  exact ⟨r, hmem.1, hmem.2, hr⟩

/-- Every unlabeled atom is disjoint from `F.inForestRoots` for `F ∈ W.minKInForests k`. -/
lemma disjoint_roots_of_mem_unlabeledForestAtoms [Finite V] {W : WeightedDigraph V} {k : ℕ}
    {U : Set V} (hU : U ∈ Digraph.unlabeledForestAtoms (W.minKInForests k))
    {F : Digraph V} (hF : F ∈ W.minKInForests k) : Disjoint F.inForestRoots U := by
  rw [Digraph.mem_unlabeledForestAtoms_iff, Digraph.isLabeledAtom_def] at hU
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  exact fun hne ↦ hU.2 ⟨F, hF, hne⟩

/-- Every unlabeled atom contains zero roots of every `F ∈ W.minKInForests k`. -/
lemma roots_inter_unlabeledAtom_ncard_eq_zero [Finite V] {W : WeightedDigraph V} {k : ℕ}
    {U : Set V} (hU : U ∈ Digraph.unlabeledForestAtoms (W.minKInForests k))
    {F : Digraph V} (hF : F ∈ W.minKInForests k) : (F.inForestRoots ∩ U).ncard = 0 := by
  rw [Set.disjoint_iff_inter_eq_empty.mp (disjoint_roots_of_mem_unlabeledForestAtoms hU hF),
    Set.ncard_empty]

/-- Under `IsStrictConvexAt W k`, each `F.inSubtreeVerts r` contains a unique labeled atom. -/
theorem existsUnique_labeledAtom_subset_inSubtreeVerts [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {F : Digraph V} (hF : F ∈ W.minKInForests k)
    {r : V} (hr : r ∈ F.inForestRoots) :
    ∃! M, M ∈ Digraph.labeledForestAtoms (W.minKInForests k) ∧ M ⊆ F.inSubtreeVerts r := by
  let B := Digraph.forestGenerators (W.minKInForests k)
  have hM₀_atom : SetAlgebra.atomThrough B r ∈ Digraph.forestAtoms (W.minKInForests k) :=
    Digraph.forestAtoms_def _ ▸ SetAlgebra.atomThrough_mem_setAlgebraAtoms B r
  have hrM₀ : r ∈ SetAlgebra.atomThrough B r := SetAlgebra.self_mem_atomThrough B r
  refine ⟨SetAlgebra.atomThrough B r,
    ⟨Digraph.mem_labeledForestAtoms_iff.mpr
        ⟨hM₀_atom, by rw [Digraph.isLabeledAtom_def]; exact ⟨F, hF, r, hr, hrM₀⟩⟩,
      atom_subset_of_mem_gen hM₀_atom hrM₀
        (Digraph.mem_forestGenerators_iff.mpr ⟨F, hF, r, hr, rfl⟩)
        (Digraph.self_mem_inSubtreeVerts F r)⟩,
    fun M ⟨hM_lab, hM_sub⟩ ↦ ?_⟩
  obtain ⟨r', hr'F, hr'M, -⟩ := exists_root_of_mem_labeledAtom hstrict hM_lab hF
  have hr'eq := eq_of_root_mem_inSubtreeVerts (W.isInForest_of_mem_minKInForests hF)
    hr hr'F (hM_sub hr'M)
  exact (Digraph.forestAtoms_disjoint_or_eq
    (Digraph.mem_labeledForestAtoms_iff.mp hM_lab).1 hM₀_atom).resolve_left fun hdisj ↦
    Set.disjoint_left.mp hdisj (hr'eq ▸ hr'M) hrM₀

private lemma ncard_roots_inter_eq_labeledAtoms_subset [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {A : Set V}
    (hA : A ∈ Digraph.forestAlgebra (W.minKInForests k)) {H : Digraph V}
    (hH : H ∈ W.minKInForests k) :
    (H.inForestRoots ∩ A).ncard =
      {M ∈ Digraph.labeledForestAtoms (W.minKInForests k) | M ⊆ A}.ncard := by
  have hH_in := W.isInForest_of_mem_minKInForests hH
  let B := Digraph.forestGenerators (W.minKInForests k)
  have hinj : Set.InjOn (SetAlgebra.atomThrough B) (H.inForestRoots ∩ A) := by
    intro r₁ ⟨hr₁, _⟩ r₂ ⟨hr₂, _⟩ heq
    have hmem : r₂ ∈ SetAlgebra.atomThrough B r₁ := heq ▸ SetAlgebra.self_mem_atomThrough B r₂
    rw [SetAlgebra.mem_atomThrough_iff] at hmem
    have hsub : r₂ ∈ H.inSubtreeVerts r₁ :=
      (hmem _ (Digraph.mem_forestGenerators_iff.mpr ⟨H, hH, r₁, hr₁, rfl⟩)).mp
        (Digraph.self_mem_inSubtreeVerts H r₁)
    exact (eq_of_root_mem_inSubtreeVerts hH_in hr₁ hr₂ hsub).symm
  have himg : SetAlgebra.atomThrough B '' (H.inForestRoots ∩ A) =
      {M ∈ Digraph.labeledForestAtoms (W.minKInForests k) | M ⊆ A} := by
    ext M; refine ⟨?_, fun ⟨hM_lab, hM_sub⟩ ↦ ?_⟩
    · rintro ⟨r, ⟨hrH, hrA⟩, rfl⟩
      exact ⟨Digraph.mem_labeledForestAtoms_iff.mpr
          ⟨Digraph.forestAtoms_def _ ▸ SetAlgebra.atomThrough_mem_setAlgebraAtoms B r,
            by rw [Digraph.isLabeledAtom_def]
               exact ⟨H, hH, r, hrH, SetAlgebra.self_mem_atomThrough B r⟩⟩,
        SetAlgebra.atomThrough_subset_of_mem (Digraph.forestAlgebra_def _ ▸ hA) hrA⟩
    · obtain ⟨r, hrH, hrM, -⟩ := exists_root_of_mem_labeledAtom hstrict hM_lab hH
      exact ⟨r, ⟨hrH, hM_sub hrM⟩,
        (atom_eq_atomThrough (Digraph.mem_labeledForestAtoms_iff.mp hM_lab).1 hrM).symm⟩
  rw [← himg, (Set.ncard_image_iff (Set.toFinite _)).mpr hinj]

/-- Under `IsStrictConvexAt W k`, `forestAlgebra (W.minKInForests k)` has `k` labeled atoms. -/
theorem ncard_labeledForestAtoms_eq [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) :
    (Digraph.labeledForestAtoms (W.minKInForests k)).ncard = k := by
  obtain ⟨F, hF⟩ := W.nonempty_minKInForests_of_isStrictConvexAt hstrict
  have h := ncard_roots_inter_eq_labeledAtoms_subset hstrict
    (Digraph.forestAlgebra_def _ ▸ (SetAlgebra.isSetAlgebra _).univ_mem) hF
  have hset : {M ∈ Digraph.labeledForestAtoms (W.minKInForests k) | M ⊆ Set.univ} =
      Digraph.labeledForestAtoms (W.minKInForests k) := by ext; simp
  rw [Set.inter_univ, ← Digraph.inForestRootCount_def,
    W.inForestRootCount_of_mem_minKInForests hF, hset] at h; exact h.symm

/-- Minimal forests in `W.minKInForests k` have equal root counts on `forestAlgebra`. -/
lemma roots_inter_ncard_eq_of_mem_forestAlgebra [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {A : Set V}
    (hA : A ∈ Digraph.forestAlgebra (W.minKInForests k)) {F G : Digraph V}
    (hF : F ∈ W.minKInForests k) (hG : G ∈ W.minKInForests k) :
    (F.inForestRoots ∩ A).ncard = (G.inForestRoots ∩ A).ncard :=
  (ncard_roots_inter_eq_labeledAtoms_subset hstrict hA hF).trans
    (ncard_roots_inter_eq_labeledAtoms_subset hstrict hA hG).symm

/-- Minimal forests in `W.minKInForests k` have equal outgoing arc counts on `forestAlgebra`. -/
theorem outArcCount_eq_of_mem_forestAlgebra [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {A : Set V}
    (hA : A ∈ Digraph.forestAlgebra (W.minKInForests k)) {F G : Digraph V}
    (hF : F ∈ W.minKInForests k) (hG : G ∈ W.minKInForests k) :
    F.setArcCount A = G.setArcCount A := by
  have h1 := (W.isInForest_of_mem_minKInForests hF).setArcCount_add_roots_inter_eq_ncard A
  have h2 := (W.isInForest_of_mem_minKInForests hG).setArcCount_add_roots_inter_eq_ncard A
  have h3 := W.roots_inter_ncard_eq_of_mem_forestAlgebra hstrict hA hF hG
  omega

private lemma inSubtreeVerts_subset_arcReplace_of_disjoint {G F : Digraph V} {D : Set V}
    {t : V} (ht : t ∈ G.inForestRoots) (hdisj : Disjoint (G.inSubtreeVerts t) D) :
    t ∈ (G.arcReplace F D).inForestRoots ∧
      G.inSubtreeVerts t ⊆ (G.arcReplace F D).inSubtreeVerts t := by
  have htD : t ∉ D := fun h ↦ Set.disjoint_left.mp hdisj (Digraph.self_mem_inSubtreeVerts G t) h
  refine ⟨by rw [Digraph.arcReplace_inForestRoots]; exact .inr ⟨htD, ht⟩, fun z hzt ↦ ?_⟩
  rw [Digraph.mem_inSubtreeVerts_iff] at hzt ⊢
  induction hzt using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab hbt ih =>
    have haD : a ∉ D := fun h ↦
      Set.disjoint_left.mp hdisj (Digraph.mem_inSubtreeVerts_iff.mpr (ReflTransGen.head hab hbt)) h
    exact ReflTransGen.head ((Digraph.arcReplace_adj_of_not_mem haD b).mpr hab) ih

/-- **Labeled-atom outgoing closedness**: `F.extBoundary M = ∅` on labeled atoms. -/
theorem extBoundary_eq_empty_of_mem_labeledForestAtoms [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {F : Digraph V} (hF : F ∈ W.minKInForests k)
    {M : Set V} (hM : M ∈ Digraph.labeledForestAtoms (W.minKInForests k)) :
    F.extBoundary M = ∅ := by
  by_contra hne
  obtain ⟨y, hy_ext⟩ := Set.ne_empty_iff_nonempty.mp hne
  rw [Digraph.mem_extBoundary_iff, Digraph.mem_outImage_iff] at hy_ext
  obtain ⟨⟨x, hxM, hxy⟩, hyM⟩ := hy_ext
  have hF_in := W.isInForest_of_mem_minKInForests hF
  obtain ⟨r, hrF, hrM, -⟩ := exists_root_of_mem_labeledAtom hstrict hM hF
  have hM_atom := (Digraph.mem_labeledForestAtoms_iff.mp hM).1
  let B := Digraph.forestGenerators (W.minKInForests k)
  have hMr := atom_subset_of_mem_gen hM_atom hrM
    (Digraph.mem_forestGenerators_iff.mpr ⟨F, hF, r, hrF, rfl⟩)
    (Digraph.self_mem_inSubtreeVerts F r)
  have hE_atom : SetAlgebra.atomThrough B y ∈ Digraph.forestAtoms (W.minKInForests k) :=
    Digraph.forestAtoms_def _ ▸ SetAlgebra.atomThrough_mem_setAlgebraAtoms B y
  obtain ⟨G, hG, s, hsG, t, htG, hst, hMs, hEt⟩ :=
    Digraph.exists_forest_atom_not_same (fun _ hH ↦ W.isInForest_of_mem_minKInForests hH)
      hM_atom hE_atom fun h ↦ hyM (h ▸ SetAlgebra.self_mem_atomThrough B y)
  obtain ⟨s', hs'G, hs'M, -⟩ := exists_root_of_mem_labeledAtom hstrict hM hG
  have hG_in := W.isInForest_of_mem_minKInForests hG
  have hsM : s ∈ M := eq_of_root_mem_inSubtreeVerts hG_in hsG hs'G (hMs hs'M) ▸ hs'M
  let D₀ := F.inSubtreeVerts r ∩ G.inSubtreeVerts s
  obtain ⟨hFG, hGF⟩ := hF_in.arcReplace_of_inter_components hG_in hrF hsG
  obtain ⟨-, -, hQ_min, -⟩ := W.roots_inter_ncard_eq_of_arcReplace_isInForest hstrict hF hG hFG hGF
  let Q := G.arcReplace F D₀
  have hrQ : r ∈ Q.inForestRoots := by
    rw [Digraph.arcReplace_inForestRoots]
    exact .inl ⟨⟨Digraph.self_mem_inSubtreeVerts F r, hMs hrM⟩, hrF⟩
  have hdisj_tD : Disjoint (G.inSubtreeVerts t) D₀ := Disjoint.mono_right Set.inter_subset_right
    (hG_in.pairwiseDisjoint_inSubtreeVerts htG hsG hst.symm)
  obtain ⟨htQ, ht_sub⟩ := inSubtreeVerts_subset_arcReplace_of_disjoint htG hdisj_tD
  have hrt_ne : r ≠ t := fun h ↦
    Set.disjoint_left.mp hdisj_tD (h ▸ Digraph.self_mem_inSubtreeVerts G r)
      ⟨Digraph.self_mem_inSubtreeVerts F r, hMs hrM⟩
  have hxQ : x ∈ Q.inSubtreeVerts t :=
    Digraph.mem_inSubtreeVerts_of_adj
      ((Digraph.arcReplace_adj_of_mem (S := D₀) ⟨hMr hxM, hMs hxM⟩ y).mpr hxy)
      (ht_sub (hEt (SetAlgebra.self_mem_atomThrough B y)))
  have hMt := atom_subset_of_mem_gen hM_atom hxM
    (Digraph.mem_forestGenerators_iff.mpr ⟨Q, hQ_min, t, htQ, rfl⟩) hxQ
  exact Set.disjoint_left.mp
    ((W.isInForest_of_mem_minKInForests hQ_min).pairwiseDisjoint_inSubtreeVerts hrQ htQ hrt_ne)
    (Digraph.self_mem_inSubtreeVerts Q r) (hMt hrM)

/-- **Labeled-atom induced tree theorem**: `(F.induce M).IsInTree` on labeled atoms. -/
theorem induce_isInTree_of_mem_labeledForestAtoms [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {F : Digraph V} (hF : F ∈ W.minKInForests k)
    {M : Set V} (hM : M ∈ Digraph.labeledForestAtoms (W.minKInForests k)) :
    (F.induce M).IsInTree := by
  have hF_in := W.isInForest_of_mem_minKInForests hF
  obtain ⟨r, hrF, hrM, hr_eq⟩ := exists_root_of_mem_labeledAtom hstrict hM hF
  have hrF_sink : F.IsSink r := Digraph.mem_inForestRoots_iff.mp hrF
  have hext := W.extBoundary_eq_empty_of_mem_labeledForestAtoms hstrict hF hM
  refine (hF_in.induce_isInTree_iff_existsUnique_sink
    (Digraph.forestAtoms_nonempty (Digraph.mem_labeledForestAtoms_iff.mp hM).1)).mpr
    ⟨⟨r, hrM⟩, fun ⟨w, _⟩ hadj ↦ hrF_sink w (F.induce_adj.mp hadj), fun ⟨x, hxM⟩ hsink ↦ ?_⟩
  have hxF : x ∈ F.inForestRoots := Digraph.mem_inForestRoots_iff.mpr fun y hxy ↦ by
    by_cases hyM : y ∈ M
    · exact hsink ⟨y, hyM⟩ (F.induce_adj.mpr hxy)
    · have hy_ext : y ∈ F.extBoundary M :=
        Digraph.mem_extBoundary_iff.mpr ⟨Digraph.mem_outImage_iff.mpr ⟨x, hxM, hxy⟩, hyM⟩
      rw [hext] at hy_ext; exact hy_ext
  exact Subtype.ext (Set.mem_singleton_iff.mp (hr_eq.subset ⟨hxF, hxM⟩))

/-- For `F ∈ W.minKInForests k` and `E ∈ forestAtoms`, some `H ∈ W.minKInForests k` agrees with
`F` on `E` and has `H.reverse.extBoundary E = ∅`. -/
theorem exists_inBoundary_eq_empty_of_mem_forestAtoms [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {F : Digraph V} (hF : F ∈ W.minKInForests k)
    {E : Set V} (hE : E ∈ Digraph.forestAtoms (W.minKInForests k)) :
    ∃ H ∈ W.minKInForests k, (∀ u ∈ E, H.Adj u = F.Adj u) ∧ H.reverse.extBoundary E = ∅ := by
  classical
  have _ : Finite (Digraph V) := Finite.of_injective (fun G : Digraph V ↦ G.Adj) fun _ _ h ↦ by
    ext u v; exact Iff.of_eq (congrFun (congrFun h u) v)
  let S : Set (Digraph V) := {H ∈ W.minKInForests k | ∀ u ∈ E, H.Adj u = F.Adj u}
  let anc : Digraph V → Set V := fun H ↦ {z : V | ∃ e ∈ E, ReflTransGen H.Adj z e}
  have hS_fin := Set.toFinite S
  obtain ⟨H, hHs, hmin⟩ := Finset.exists_min_image hS_fin.toFinset (fun H ↦ (anc H).ncard)
    (hS_fin.toFinset_nonempty.mpr ⟨F, hF, fun _ _ ↦ rfl⟩)
  obtain ⟨hH, hHE⟩ := hS_fin.mem_toFinset.mp hHs
  refine ⟨H, hH, hHE, Set.eq_empty_iff_forall_notMem.mpr fun x hx_ext ↦ ?_⟩
  rw [Digraph.mem_extBoundary_iff, Digraph.outImage_reverse, Digraph.mem_inImage_iff] at hx_ext
  obtain ⟨⟨w, hwE, hxw⟩, hxE⟩ := hx_ext
  have hH_in := W.isInForest_of_mem_minKInForests hH
  obtain ⟨rH, hrH, hErH⟩ := Digraph.forestAtom_subset_inSubtreeVerts hH hH_in hE
  let B := Digraph.forestGenerators (W.minKInForests k)
  have hEx : SetAlgebra.atomThrough B x ∈ Digraph.forestAtoms (W.minKInForests k) :=
    Digraph.forestAtoms_def _ ▸ SetAlgebra.atomThrough_mem_setAlgebraAtoms B x
  obtain ⟨G, hG, s, hsG, t, htG, hst, hEs, hExt⟩ :=
    Digraph.exists_forest_atom_not_same (fun _ hH' ↦ W.isInForest_of_mem_minKInForests hH')
      hE hEx fun h ↦ hxE (h ▸ SetAlgebra.self_mem_atomThrough B x)
  have hxs : x ∉ G.inSubtreeVerts s := fun h ↦ Set.disjoint_left.mp
    ((W.isInForest_of_mem_minKInForests hG).pairwiseDisjoint_inSubtreeVerts hsG htG hst)
    h (hExt (SetAlgebra.self_mem_atomThrough B x))
  let D₁ := H.inSubtreeVerts rH \ G.inSubtreeVerts s
  obtain ⟨hHG, hGH⟩ := hH_in.arcReplace_of_sdiff_components
    (W.isInForest_of_mem_minKInForests hG) hrH hsG
  obtain ⟨-, hH'_min, -, -⟩ := W.roots_inter_ncard_eq_of_arcReplace_isInForest hstrict hH hG hHG hGH
  let H' := H.arcReplace G D₁
  have hH'_S : H' ∈ S := ⟨hH'_min, fun u huE ↦
    (Digraph.adj_arcReplace_eq_of_not_mem (D := D₁) fun huD ↦ huD.2 (hEs huE)).trans (hHE u huE)⟩
  have hsub : anc H' ⊆ anc H ∩ G.inSubtreeVerts s := by
    rintro z ⟨e, heE, hze⟩
    induction hze using ReflTransGen.head_induction_on with
    | refl => exact ⟨⟨e, heE, .refl⟩, hEs heE⟩
    | @head a b hab _ ih =>
      by_cases haD : a ∈ D₁
      · exact False.elim (haD.2 (Digraph.mem_inSubtreeVerts_of_adj
          ((Digraph.arcReplace_adj_of_mem haD b).mp hab) ih.2))
      · have habH := (Digraph.arcReplace_adj_of_not_mem haD b).mp hab
        obtain ⟨e', he'E, hbe'⟩ := ih.1
        have ha_rH : a ∈ H.inSubtreeVerts rH :=
          Digraph.mem_inSubtreeVerts_iff.mpr
            ((ReflTransGen.head habH hbe').trans (Digraph.mem_inSubtreeVerts_iff.mp (hErH he'E)))
        exact ⟨⟨e', he'E, ReflTransGen.head habH hbe'⟩, of_not_not fun has ↦ haD ⟨ha_rH, has⟩⟩
  have hlt : (anc H').ncard < (anc H).ncard := Set.ncard_lt_ncard ⟨fun z hz ↦ (hsub hz).1,
    fun hsub' ↦ hxs (hsub (hsub' ⟨w, hwE, ReflTransGen.single hxw⟩)).2⟩ (Set.toFinite _)
  exact Nat.not_le.mpr hlt (hmin H' (hS_fin.mem_toFinset.mpr hH'_S))

/-- Minimal forests in `W.minKInForests k` have equal outgoing weight on `forestAlgebra`. -/
theorem setWeight_eq_of_mem_forestAlgebra [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {A : Set V}
    (hA : A ∈ Digraph.forestAlgebra (W.minKInForests k)) {F G : Digraph V}
    (hF : F ∈ W.minKInForests k) (hG : G ∈ W.minKInForests k) :
    W.setWeight F A = W.setWeight G A := by
  have hatom : ∀ {E : Set V}, E ∈ Digraph.forestAtoms (W.minKInForests k) →
      W.setWeight F E = W.setWeight G E := fun hE ↦ by
    obtain ⟨F₀, hF₀, hF₀E, hinF⟩ := W.exists_inBoundary_eq_empty_of_mem_forestAtoms hstrict hF hE
    obtain ⟨G₀, hG₀, hG₀E, hinG⟩ := W.exists_inBoundary_eq_empty_of_mem_forestAtoms hstrict hG hE
    obtain ⟨-, -, -, hwt⟩ := W.roots_inter_ncard_eq_of_arcReplace_isInForest hstrict hF₀ hG₀
      ((W.isInForest_of_mem_minKInForests hF₀).arcReplace_of_inBoundary_eq_empty
        (W.isInForest_of_mem_minKInForests hG₀) hinF)
      ((W.isInForest_of_mem_minKInForests hG₀).arcReplace_of_inBoundary_eq_empty
        (W.isInForest_of_mem_minKInForests hF₀) hinG)
    rw [← W.setWeight_eq_of_forall_adj_eq hF₀E, hwt, W.setWeight_eq_of_forall_adj_eq hG₀E]
  have hSA_fin := Set.toFinite {E ∈ Digraph.forestAtoms (W.minKInForests k) | E ⊆ A}
  let s := hSA_fin.toFinset
  have hdisj : (s : Set (Set V)).PairwiseDisjoint (fun E ↦ E) := fun _ h₁ _ h₂ hne ↦
    (Digraph.forestAtoms_disjoint_or_eq (hSA_fin.mem_toFinset.mp h₁).1
      (hSA_fin.mem_toFinset.mp h₂).1).resolve_right hne
  have hcov : (⋃ E ∈ s, E) = A := by
    ext v; simp only [s, Set.mem_iUnion, hSA_fin.mem_toFinset, exists_prop]
    refine ⟨fun ⟨_, ⟨_, hsub⟩, hv⟩ ↦ hsub hv, fun hv ↦ ?_⟩
    let B := Digraph.forestGenerators (W.minKInForests k)
    exact ⟨SetAlgebra.atomThrough B v,
      ⟨Digraph.forestAtoms_def _ ▸ SetAlgebra.atomThrough_mem_setAlgebraAtoms B v,
        SetAlgebra.atomThrough_subset_of_mem (Digraph.forestAlgebra_def _ ▸ hA) hv⟩,
      SetAlgebra.self_mem_atomThrough B v⟩
  rw [← hcov, W.setWeight_biUnion_finset F s hdisj, W.setWeight_biUnion_finset G s hdisj]
  exact Finset.sum_congr rfl fun _ hEs ↦ hatom (hSA_fin.mem_toFinset.mp hEs).1

/-- Outgoing weight on `forestAlgebra (W.minKInForests k)` (`0` when `minKInForests k = ∅`). -/
noncomputable def forestAlgebraMeasure [Finite V] (W : WeightedDigraph V) (k : ℕ) (A : Set V) :
    ℝ := by classical exact if h : (W.minKInForests k).Nonempty then W.setWeight h.some A else 0

lemma forestAlgebraMeasure_def [Finite V] (W : WeightedDigraph V) (k : ℕ) (A : Set V) :
    W.forestAlgebraMeasure k A = by
      classical exact if h : (W.minKInForests k).Nonempty then W.setWeight h.some A else 0 := by rfl

/-- Under `IsStrictConvexAt W k`, `W.forestAlgebraMeasure k A = W.setWeight F A` on the algebra. -/
theorem forestAlgebraMeasure_eq_setWeight [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {A : Set V}
    (hA : A ∈ Digraph.forestAlgebra (W.minKInForests k)) {F : Digraph V}
    (hF : F ∈ W.minKInForests k) : W.forestAlgebraMeasure k A = W.setWeight F A := by
  classical
  have hne : (W.minKInForests k).Nonempty := ⟨F, hF⟩
  have hdef : W.forestAlgebraMeasure k A = W.setWeight hne.some A := by
    rw [forestAlgebraMeasure_def]; split_ifs; rfl
  exact hdef.trans (W.setWeight_eq_of_mem_forestAlgebra hstrict hA hne.some_mem hF)

/-- **Partition additivity of `forestAlgebraMeasure`** over any measurable partition of `univ`. -/
theorem minForestWeight_eq_sum_forestAlgebraMeasure [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {ι : Type*} (s : Finset ι) {f : ι → Set V}
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hcov : (⋃ i ∈ s, f i) = Set.univ)
    (hmem : ∀ i ∈ s, f i ∈ Digraph.forestAlgebra (W.minKInForests k)) :
    ((∑ i ∈ s, W.forestAlgebraMeasure k (f i) : ℝ) : EReal) = W.minForestWeight k := by
  obtain ⟨F, hF⟩ := W.nonempty_minKInForests_of_isStrictConvexAt hstrict
  have hsum : ∑ i ∈ s, W.forestAlgebraMeasure k (f i) = W.totalWeight F := by
    rw [Finset.sum_congr rfl fun i hi ↦ W.forestAlgebraMeasure_eq_setWeight hstrict (hmem i hi) hF,
      ← W.setWeight_biUnion_finset F s hdisj, hcov, W.totalWeight_def]
  rw [hsum, (W.mem_minKInForests_iff.mp hF).2]

/-- Summing `W.forestAlgebraMeasure k` over all atoms recovers `W.minForestWeight k`. -/
theorem minForestWeight_eq_sum_forestAtoms [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) :
    ((∑ E ∈ (Set.toFinite (Digraph.forestAtoms (W.minKInForests k))).toFinset,
      W.forestAlgebraMeasure k E : ℝ) : EReal) = W.minForestWeight k := by
  let hfin := Set.toFinite (Digraph.forestAtoms (W.minKInForests k))
  refine W.minForestWeight_eq_sum_forestAlgebraMeasure hstrict hfin.toFinset
    (fun _ h₁ _ h₂ hne ↦ (Digraph.forestAtoms_disjoint_or_eq (hfin.mem_toFinset.mp h₁)
      (hfin.mem_toFinset.mp h₂)).resolve_right hne) ?_
    (fun _ hE ↦ Digraph.forestAtoms_subset_forestAlgebra (hfin.mem_toFinset.mp hE))
  ext v; simp only [Set.mem_iUnion, hfin.mem_toFinset, exists_prop, Set.mem_univ, iff_true]
  exact ⟨SetAlgebra.atomThrough (Digraph.forestGenerators (W.minKInForests k)) v,
    Digraph.forestAtoms_def _ ▸ SetAlgebra.atomThrough_mem_setAlgebraAtoms _ v,
    SetAlgebra.self_mem_atomThrough _ v⟩

/-- Replacing arcs on `A ∈ Digraph.forestAlgebra (W.minKInForests k)` preserves minimality. -/
theorem arcReplace_mem_minKInForests_of_mem_forestAlgebra [Finite V] {W : WeightedDigraph V}
    {k : ℕ} (hstrict : W.IsStrictConvexAt k) {F G : Digraph V} (hF : F ∈ W.minKInForests k)
    (hG : G ∈ W.minKInForests k) {A : Set V} (hA : A ∈ Digraph.forestAlgebra (W.minKInForests k))
    (hFG : (F.arcReplace G A).IsInForest) : F.arcReplace G A ∈ W.minKInForests k := by
  have hroots := W.roots_inter_ncard_eq_of_mem_forestAlgebra hstrict hA hF hG
  have hrel := Digraph.inForestRootCount_arcReplace_add_inter F G A
  have hFcnt := W.inForestRootCount_of_mem_minKInForests hF
  have hF_le : F ≤ W.graph := (Digraph.mem_kInForests_iff.mp (W.mem_minKInForests_iff.mp hF).1).1
  have hG_le : G ≤ W.graph := (Digraph.mem_kInForests_iff.mp (W.mem_minKInForests_iff.mp hG).1).1
  have hPin : F.arcReplace G A ∈ W.graph.kInForests k :=
    Digraph.mem_kInForests_iff.mpr ⟨Digraph.arcReplace_le hF_le hG_le A, hFG, by omega⟩
  have hwt : W.totalWeight (F.arcReplace G A) = W.totalWeight F := by
    rw [W.totalWeight_eq_setWeight_add_compl (F.arcReplace G A) A,
      W.totalWeight_eq_setWeight_add_compl F A, W.setWeight_arcReplace_of_subset F G (fun _ h ↦ h),
      W.setWeight_arcReplace_compl F G A, W.setWeight_eq_of_mem_forestAlgebra hstrict hA hG hF]
  exact W.mem_minKInForests_of_le hPin hF (le_of_eq hwt)

/-- Minimality of arc replacement on `A ∈ forestAlgebra` when `F` has no arcs entering `A`. -/
theorem arcReplace_mem_minKInForests_of_inBoundary_eq_empty [Finite V] {W : WeightedDigraph V}
    {k : ℕ} (hstrict : W.IsStrictConvexAt k) {F G : Digraph V} (hF : F ∈ W.minKInForests k)
    (hG : G ∈ W.minKInForests k) {A : Set V} (hA : A ∈ Digraph.forestAlgebra (W.minKInForests k))
    (hin : F.reverse.extBoundary A = ∅) : F.arcReplace G A ∈ W.minKInForests k :=
  W.arcReplace_mem_minKInForests_of_mem_forestAlgebra hstrict hF hG hA
    ((W.isInForest_of_mem_minKInForests hF).arcReplace_of_inBoundary_eq_empty
      (W.isInForest_of_mem_minKInForests hG) hin)

private lemma atom_variational_bound_and_attainment [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {E : Set V} (hE : E ∈ Digraph.forestAtoms (W.minKInForests k))
    {F : Digraph V} (hle : F ≤ W.graph) (hF : F.IsInForest)
    (hroots : ∀ H ∈ W.minKInForests k, (H.inForestRoots ∩ E).ncard = (F.inForestRoots ∩ E).ncard) :
    W.forestAlgebraMeasure k E ≤ W.setWeight F E ∧
      (W.setWeight F E = W.forestAlgebraMeasure k E →
        ∃ P ∈ W.minKInForests k, ∀ u ∈ E, P.Adj u = F.Adj u) := by
  obtain ⟨H₀, hH₀⟩ := W.nonempty_minKInForests_of_isStrictConvexAt hstrict
  obtain ⟨H, hH, -, hinH⟩ := W.exists_inBoundary_eq_empty_of_mem_forestAtoms hstrict hH₀ hE
  have hP_in := (W.isInForest_of_mem_minKInForests hH).arcReplace_of_inBoundary_eq_empty hF hinH
  have hHE_roots := hroots H hH
  have hrel := Digraph.inForestRootCount_arcReplace_add_inter H F E
  have hHcnt := W.inForestRootCount_of_mem_minKInForests hH
  have hH' := W.mem_minKInForests_iff.mp hH
  have hPin : H.arcReplace F E ∈ W.graph.kInForests k :=
    Digraph.mem_kInForests_iff.mpr
      ⟨Digraph.arcReplace_le (Digraph.mem_kInForests_iff.mp hH'.1).1 hle E, hP_in, by omega⟩
  have hwt_le : W.totalWeight H ≤ W.totalWeight (H.arcReplace F E) :=
    EReal.coe_le_coe_iff.mp (hH'.2.symm ▸ W.minForestWeight_le_of_mem hPin)
  have hdecomp : W.totalWeight (H.arcReplace F E) - W.totalWeight H =
      W.setWeight F E - W.forestAlgebraMeasure k E := by
    rw [W.totalWeight_eq_setWeight_add_compl (H.arcReplace F E) E,
      W.totalWeight_eq_setWeight_add_compl H E, W.setWeight_arcReplace_of_subset H F (fun _ h ↦ h),
      W.setWeight_arcReplace_compl H F E,
      W.forestAlgebraMeasure_eq_setWeight hstrict (Digraph.forestAtoms_subset_forestAlgebra hE) hH]
    ring
  exact ⟨by linarith, fun heq ↦ ⟨H.arcReplace F E, W.mem_minKInForests_of_le hPin hH (by linarith),
    fun _ hu ↦ Digraph.adj_arcReplace_eq_of_mem hu⟩⟩

/-- **Variational lower bound on labeled atoms** for entering subforests with one root in `M`. -/
theorem forestAlgebraMeasure_le_setWeight_of_mem_labeledForestAtoms [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {M : Set V} (hM : M ∈ Digraph.labeledForestAtoms (W.minKInForests k)) {F : Digraph V}
    (hle : F ≤ W.graph) (hF : F.IsInForest) (hroots : (F.inForestRoots ∩ M).ncard = 1) :
    W.forestAlgebraMeasure k M ≤ W.setWeight F M :=
  (atom_variational_bound_and_attainment hstrict
    (Digraph.mem_labeledForestAtoms_iff.mp hM).1 hle hF fun _ hH ↦
      (W.roots_inter_labeledAtom_ncard_eq_one hstrict hM hH).trans hroots.symm).1

/-- **Variational attainment on labeled atoms**: equality implies `F.induce M = P.induce M` for
some `P ∈ W.minKInForests k`. -/
theorem exists_induce_eq_of_forestAlgebraMeasure_eq_setWeight [Finite V] {W : WeightedDigraph V}
    {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {M : Set V} (hM : M ∈ Digraph.labeledForestAtoms (W.minKInForests k)) {F : Digraph V}
    (hle : F ≤ W.graph) (hF : F.IsInForest) (hroots : (F.inForestRoots ∩ M).ncard = 1)
    (heq : W.setWeight F M = W.forestAlgebraMeasure k M) :
    ∃ P ∈ W.minKInForests k, P.induce M = F.induce M := by
  obtain ⟨P, hP, hadj⟩ := (atom_variational_bound_and_attainment hstrict
    (Digraph.mem_labeledForestAtoms_iff.mp hM).1 hle hF fun _ hH ↦
      (W.roots_inter_labeledAtom_ncard_eq_one hstrict hM hH).trans hroots.symm).2 heq
  exact ⟨P, hP, Digraph.induce_eq_of_forall_mem hadj⟩

/-- **Variational lower bound on unlabeled atoms** for entering subforests with no roots in `U`. -/
theorem forestAlgebraMeasure_le_setWeight_of_mem_unlabeledForestAtoms [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {U : Set V} (hU : U ∈ Digraph.unlabeledForestAtoms (W.minKInForests k))
    {F : Digraph V} (hle : F ≤ W.graph) (hF : F.IsInForest) (hdisj : Disjoint F.inForestRoots U) :
    W.forestAlgebraMeasure k U ≤ W.setWeight F U := by
  have hF0 : (F.inForestRoots ∩ U).ncard = 0 := by
    rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, Set.ncard_empty]
  exact (atom_variational_bound_and_attainment hstrict
    (Digraph.mem_unlabeledForestAtoms_iff.mp hU).1 hle hF fun _ hH ↦
      (W.roots_inter_unlabeledAtom_ncard_eq_zero hU hH).trans hF0.symm).1

/-- **Variational attainment on unlabeled atoms**: equality implies agreement on `U` with some
`P ∈ W.minKInForests k`. -/
theorem exists_adj_eq_of_forestAlgebraMeasure_eq_setWeight [Finite V] {W : WeightedDigraph V}
    {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {U : Set V} (hU : U ∈ Digraph.unlabeledForestAtoms (W.minKInForests k)) {F : Digraph V}
    (hle : F ≤ W.graph) (hF : F.IsInForest) (hdisj : Disjoint F.inForestRoots U)
    (heq : W.setWeight F U = W.forestAlgebraMeasure k U) :
    ∃ P ∈ W.minKInForests k, ∀ u ∈ U, P.Adj u = F.Adj u := by
  have hF0 : (F.inForestRoots ∩ U).ncard = 0 := by
    rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, Set.ncard_empty]
  exact (atom_variational_bound_and_attainment hstrict
    (Digraph.mem_unlabeledForestAtoms_iff.mp hU).1 hle hF fun _ hH ↦
      (W.roots_inter_unlabeledAtom_ncard_eq_zero hU hH).trans hF0.symm).2 heq

/-- **Refinement of `(k - 1)`-minimal forests under strict convexity**: for every
`F ∈ W.minKInForests (k - 1)`, there exist `P ∈ W.minKInForests k` and a labeled atom `M` such that
`P` agrees with `F` outside `M` and `F.induce M` is an entering tree. -/
theorem exists_succ_mem_minKInForests_and_induce_isInTree [Finite V] [Nonempty V]
    {W : WeightedDigraph V} {k : ℕ} (hstrict : W.IsStrictConvexAt k)
    {F : Digraph V} (hF : F ∈ W.minKInForests (k - 1)) :
    ∃ P ∈ W.minKInForests k, ∃ M ∈ Digraph.labeledForestAtoms (W.minKInForests k),
      (∀ u, u ∉ M → P.Adj u = F.Adj u) ∧ (F.induce M).IsInTree := by
  classical
  have hk := (W.one_le_and_le_card_of_isStrictConvexAt hstrict).1
  have hF_in := W.isInForest_of_mem_minKInForests hF
  let B := Digraph.forestGenerators (W.minKInForests k)
  let L := Digraph.labeledForestAtoms (W.minKInForests k)
  have hexM : ∃ M ∈ L, Disjoint F.inForestRoots M := by
    by_contra hall; push Not at hall
    have hsub : L ⊆ SetAlgebra.atomThrough B '' F.inForestRoots := fun M hM ↦ by
      obtain ⟨r, hrF, hrM⟩ := Set.not_disjoint_iff.mp (hall M hM)
      exact ⟨r, hrF, (atom_eq_atomThrough (Digraph.mem_labeledForestAtoms_iff.mp hM).1 hrM).symm⟩
    have h1 : L.ncard ≤ F.inForestRoots.ncard :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    have h2 : L.ncard = k := W.ncard_labeledForestAtoms_eq hstrict
    have h3 : F.inForestRoots.ncard = k - 1 :=
      Digraph.inForestRootCount_def F ▸ W.inForestRootCount_of_mem_minKInForests hF
    omega
  obtain ⟨M, hM, hdisj_FM⟩ := hexM
  have hM_atom := (Digraph.mem_labeledForestAtoms_iff.mp hM).1
  obtain ⟨H₀, hH₀⟩ := W.nonempty_minKInForests_of_isStrictConvexAt hstrict
  obtain ⟨H, hH, -, hinH⟩ := W.exists_inBoundary_eq_empty_of_mem_forestAtoms hstrict hH₀ hM_atom
  have hH_in := W.isInForest_of_mem_minKInForests hH
  obtain ⟨rH, hrH, hrHM, hrH_eq⟩ := exists_root_of_mem_labeledAtom hstrict hM hH
  have hM_comp : M = H.inSubtreeVerts rH := by
    refine Set.Subset.antisymm
      (atom_subset_of_mem_gen hM_atom hrHM
        (Digraph.mem_forestGenerators_iff.mpr ⟨H, hH, rH, hrH, rfl⟩)
        (Digraph.self_mem_inSubtreeVerts H rH))
      fun z hz ↦ of_not_not fun hzM ↦ ?_
    obtain ⟨u, huM, v, hvM, huv⟩ :=
      Digraph.exists_entry_arc_of_mem_inSubtreeVerts (Digraph.mem_inSubtreeVerts_iff.mp hz)
        hzM hrHM
    have hu_in : u ∈ H.reverse.extBoundary M :=
      Digraph.mem_extBoundary_iff.mpr
        ⟨Digraph.outImage_reverse H M ▸ Digraph.mem_inImage_iff.mpr ⟨v, hvM, huv⟩, huM⟩
    rw [hinH] at hu_in; exact hu_in
  have hboth : (H.arcReplace F M).IsInForest ∧ (F.arcReplace H M).IsInForest :=
    hM_comp ▸ hH_in.arcReplace_of_component hF_in hrH
  have hHM_cnt := W.roots_inter_labeledAtom_ncard_eq_one hstrict hM hH
  have hFM_cnt : (F.inForestRoots ∩ M).ncard = 0 := by
    rw [Set.disjoint_iff_inter_eq_empty.mp hdisj_FM, Set.ncard_empty]
  obtain ⟨hQ_min, hP_min⟩ := W.arcReplace_mem_minKInForests_of_add (by omega : k = (k - 1) + 1)
    hH hF hboth.1 hboth.2 (by omega)
  refine ⟨F.arcReplace H M, hP_min, M, hM, fun _ hu ↦ Digraph.adj_arcReplace_eq_of_not_mem hu, ?_⟩
  by_contra hnot_tree
  have hFM_in : (F.induce M).IsInForest := hF_in.induce M
  obtain ⟨a₀, ha₀⟩ := Digraph.forestAtoms_nonempty hM_atom
  let s₁ : M := (F.induce M).inForestRoot ⟨a₀, ha₀⟩
  have hs₁ : (F.induce M).IsSink s₁ := hFM_in.inForestRoot_isSink _
  have hs₁_root : s₁ ∈ (F.induce M).inForestRoots := Digraph.mem_inForestRoots_iff.mpr hs₁
  have hex_s₂ : ∃ s₂ : M, (F.induce M).IsSink s₂ ∧ s₂ ≠ s₁ := by
    by_contra huniq; push Not at huniq
    exact hnot_tree ((hF_in.induce_isInTree_iff_existsUnique_sink ⟨a₀, ha₀⟩).mpr ⟨s₁, hs₁, huniq⟩)
  obtain ⟨s₂, hs₂, hs₂₁⟩ := hex_s₂
  have hs₂_root : s₂ ∈ (F.induce M).inForestRoots := Digraph.mem_inForestRoots_iff.mpr hs₂
  let comp : M → Set V := fun s ↦ Subtype.val '' (F.induce M).inSubtreeVerts s
  have hcomp_disj : Disjoint (comp s₁) (comp s₂) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    exact Set.disjoint_left.mp (hFM_in.pairwiseDisjoint_inSubtreeVerts hs₁_root hs₂_root hs₂₁.symm)
      hz₁ (Subtype.ext heq ▸ hz₂)
  obtain ⟨sC, hsC_sink, hrHC⟩ : ∃ sC : M, (F.induce M).IsSink sC ∧ rH ∉ comp sC :=
    if hr₁ : rH ∈ comp s₁ then ⟨s₂, hs₂, fun hr₂ ↦ Set.disjoint_left.mp hcomp_disj hr₁ hr₂⟩
    else ⟨s₁, hs₁, hr₁⟩
  have hsC_root : sC ∈ (F.induce M).inForestRoots := Digraph.mem_inForestRoots_iff.mpr hsC_sink
  let C := comp sC
  have hCM : C ⊆ M := fun _ ⟨z, _, hz⟩ ↦ hz ▸ z.property
  have hxC : sC.val ∈ C := ⟨sC, Digraph.self_mem_inSubtreeVerts (F.induce M) sC, rfl⟩
  obtain ⟨yC, hxyC⟩ : ∃ yC : V, F.Adj sC.val yC := by
    by_contra hall; push Not at hall
    exact Set.disjoint_left.mp hdisj_FM (Digraph.mem_inForestRoots_iff.mpr hall) sC.property
  have hyCM : yC ∉ M := fun hy ↦ hsC_sink ⟨yC, hy⟩ (F.induce_adj.mpr hxyC)
  let Q := H.arcReplace F M
  have hQ_in := W.isInForest_of_mem_minKInForests hQ_min
  have hinQC : Q.reverse.extBoundary C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a ha_ext ↦ by
    rw [Digraph.mem_extBoundary_iff, Digraph.outImage_reverse, Digraph.mem_inImage_iff] at ha_ext
    obtain ⟨⟨_, ⟨zb, hzb, rfl⟩, habQ⟩, haC⟩ := ha_ext
    by_cases haM : a ∈ M
    · exact haC ⟨⟨a, haM⟩, Digraph.mem_inSubtreeVerts_of_adj
        (F.induce_adj.mpr ((Digraph.arcReplace_adj_of_mem haM zb.val).mp habQ)) hzb, rfl⟩
    · have ha_in : a ∈ H.reverse.extBoundary M :=
        Digraph.mem_extBoundary_iff.mpr
          ⟨Digraph.outImage_reverse H M ▸ Digraph.mem_inImage_iff.mpr
            ⟨zb.val, zb.property, (Digraph.arcReplace_adj_of_not_mem haM zb.val).mp habQ⟩, haM⟩
      rw [hinH] at ha_in; exact ha_in
  have houtQC : Q.extBoundary C ⊆ {yC} := fun v hv_ext ↦ by
    rw [Digraph.mem_extBoundary_iff, Digraph.mem_outImage_iff] at hv_ext
    obtain ⟨⟨_, ⟨zu, hzu, rfl⟩, huvQ⟩, hvC⟩ := hv_ext
    have huvF := (Digraph.arcReplace_adj_of_mem zu.property v).mp huvQ
    have hvM : v ∉ M := fun hvM ↦ hvC ⟨⟨v, hvM⟩,
      hFM_in.mem_inSubtreeVerts_of_root_of_adj hsC_root (F.induce_adj.mpr huvF) hzu, rfl⟩
    have hzu_sink : (F.induce M).IsSink zu := fun w hzw ↦
      hvM (hF_in.eq_of_adj_left huvF (F.induce_adj.mp hzw) ▸ w.property)
    have hzu_eq := eq_of_root_mem_inSubtreeVerts hFM_in hsC_root
      (Digraph.mem_inForestRoots_iff.mpr hzu_sink) hzu
    exact Set.mem_singleton_iff.mpr (hF_in.eq_of_adj_left huvF (hzu_eq ▸ hxyC))
  have hHQ_in : (H.arcReplace Q C).IsInForest :=
    hH_in.arcReplace_of_unreachable hQ_in fun x hx y hy_in hxy ↦ hyCM <| by
      rw [Digraph.mem_extBoundary_iff, Digraph.outImage_reverse, Digraph.mem_inImage_iff] at hy_in
      obtain ⟨⟨d, hdC, hyd⟩, _⟩ := hy_in
      have hx_eq : x = yC := Set.mem_singleton_iff.mp (houtQC hx)
      have hyM : y ∈ H.inSubtreeVerts rH := by
        have hd_eq : d ∈ H.inSubtreeVerts rH := hM_comp ▸ hCM hdC
        exact Digraph.mem_inSubtreeVerts_iff.mpr
          (ReflTransGen.head hyd (Digraph.mem_inSubtreeVerts_iff.mp hd_eq))
      rw [hM_comp]
      exact Digraph.mem_inSubtreeVerts_iff.mpr
        ((hx_eq ▸ hxy).trans (Digraph.mem_inSubtreeVerts_iff.mp hyM))
  have hQH_in := hQ_in.arcReplace_of_inBoundary_eq_empty hH_in hinQC
  have hHC0 : (H.inForestRoots ∩ C).ncard = 0 :=
    (Set.ncard_eq_zero (Set.toFinite _)).mpr <| Set.eq_empty_of_forall_notMem fun q ⟨hqH, hqC⟩ ↦
      hrHC (Set.mem_singleton_iff.mp (hrH_eq.subset ⟨hqH, hCM hqC⟩) ▸ hqC)
  have hQC0 : (Q.inForestRoots ∩ C).ncard = 0 :=
    (Set.ncard_eq_zero (Set.toFinite _)).mpr <| Set.eq_empty_of_forall_notMem fun q ⟨hqQ, hqC⟩ ↦ by
      rw [Digraph.arcReplace_inForestRoots] at hqQ
      exact hqQ.elim (fun h ↦ Set.disjoint_left.mp hdisj_FM h.2 (hCM hqC)) (fun h ↦ h.1 (hCM hqC))
  obtain ⟨hR_min, -⟩ := W.arcReplace_mem_minKInForests_of_eq hH hQ_min hHQ_in hQH_in
    (hHC0.trans hQC0.symm)
  let R := H.arcReplace Q C
  have hrHR : rH ∈ R.inForestRoots := by
    rw [Digraph.arcReplace_inForestRoots]; exact .inr ⟨hrHC, hrH⟩
  let tH := H.inForestRoot yC
  have htH : tH ∈ H.inForestRoots :=
    Digraph.mem_inForestRoots_iff.mpr (hH_in.inForestRoot_isSink yC)
  have htH_ne : tH ≠ rH := fun heq ↦
    hyCM (hM_comp.symm ▸ heq ▸
      Digraph.mem_inSubtreeVerts_iff.mpr (hH_in.reflTransGen_inForestRoot yC))
  have hdisj_tC := Disjoint.mono_right (hCM.trans hM_comp.subset)
    (hH_in.pairwiseDisjoint_inSubtreeVerts htH hrH htH_ne)
  obtain ⟨htHR, htH_sub⟩ := inSubtreeVerts_subset_arcReplace_of_disjoint (F := Q) htH hdisj_tC
  have hsCR : sC.val ∈ R.inSubtreeVerts tH :=
    Digraph.mem_inSubtreeVerts_of_adj
      ((Digraph.arcReplace_adj_of_mem hxC yC).mpr
        ((Digraph.arcReplace_adj_of_mem sC.property yC).mpr hxyC))
      (htH_sub (Digraph.mem_inSubtreeVerts_iff.mpr (hH_in.reflTransGen_inForestRoot yC)))
  have hMtH := atom_subset_of_mem_gen hM_atom sC.property
    (Digraph.mem_forestGenerators_iff.mpr ⟨R, hR_min, tH, htHR, rfl⟩) hsCR
  exact Set.disjoint_left.mp
    ((W.isInForest_of_mem_minKInForests hR_min).pairwiseDisjoint_inSubtreeVerts hrHR htHR
      htH_ne.symm) (Digraph.self_mem_inSubtreeVerts R rH) (hMtH hrHM)

/-- Under `IsStrictConvexAt W k`, for every `F ∈ W.minKInForests (k - 1)` and every unlabeled atom
`U ∈ Digraph.unlabeledForestAtoms (W.minKInForests k)`, `F.induce U = P.induce U` for some
`P ∈ W.minKInForests k`. -/
theorem induce_mem_of_pred_unlabeledAtom [Finite V] {W : WeightedDigraph V} {k : ℕ}
    (hstrict : W.IsStrictConvexAt k) {F : Digraph V} (hF : F ∈ W.minKInForests (k - 1))
    {U : Set V} (hU : U ∈ Digraph.unlabeledForestAtoms (W.minKInForests k)) :
    ∃ P ∈ W.minKInForests k, P.induce U = F.induce U := by
  have hU_mem := Digraph.mem_unlabeledForestAtoms_iff.mp hU
  obtain ⟨v₀, _⟩ := Digraph.forestAtoms_nonempty hU_mem.1
  have _ : Nonempty V := ⟨v₀⟩
  obtain ⟨P, hP, M, hM, hout, -⟩ := W.exists_succ_mem_minKInForests_and_induce_isInTree hstrict hF
  have hM_mem := Digraph.mem_labeledForestAtoms_iff.mp hM
  have hdisj := (Digraph.forestAtoms_disjoint_or_eq hU_mem.1 hM_mem.1).resolve_right fun h ↦
    hU_mem.2 (h ▸ hM_mem.2)
  exact ⟨P, hP, Digraph.induce_eq_of_forall_mem fun u hu ↦ hout u (Set.disjoint_left.mp hdisj hu)⟩

end WeightedDigraph

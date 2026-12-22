module

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Polymatroid.Geometry

/-!
# Ground-Set Induced Matroids, Polymatroid Flats, and Defect

Greatest-equal-rank closure characterizations of matroid and polymatroid closure, the finite
complete lattice `Polymatroid.Flat` of bundled polymatroid flats, the Sims–Bonin–de Mier cyclic-flat
rank formula and contraction cyclic-core identity for matroids, polymatroid defect
`Polymatroid.defect`, and the ground-set induced matroid `Polymatroid.inducedMatroid` with its rank,
defect-independence, loop, minor, and isomorphism APIs.

## Main declarations

- `Matroid.isGreatest_closure_of_finite`, `Polymatroid.isGreatest_closure`, `Polymatroid.IsFlat`,
  `Polymatroid.Flat`: greatest-equal-rank closure characterizations and the finite complete lattice
  of polymatroid flats.
- `Matroid.rk_le_rk_add_ncard_sdiff_of_isCyclicFlat`, `Matroid.exists_isCyclicFlat_rk_eq`,
  `Matroid.rk_eq_sInf_cyclicFlat`, `Matroid.contract_restrict_cyclicCore`: Sims–Bonin–de Mier
  cyclic-flat rank formula and contraction cyclic-core compatibility.
- `Polymatroid.defect`, `Polymatroid.defect_inter_add_defect_union_le`,
  `Polymatroid.defect_union_eq`, `Polymatroid.contract_defect_of_subset`,
  `Polymatroid.contract_defect_sdiff`: integer polymatroid defect, submodularity, and minor
  formulas.
- `Polymatroid.inducedMatroid`, `Polymatroid.inducedMatroid_rk_eq_sInf`,
  `Polymatroid.inducedMatroid_indep_iff`, `Polymatroid.restrict_inducedMatroid`,
  `Polymatroid.delete_inducedMatroid`, `Polymatroid.contract_inducedMatroid_of_rk_eq`,
  `Polymatroid.Iso.inducedMatroid`: ground-set induced matroids and minor/isomorphism permanence.

## References

* Vladislav Pokidkin, *Combinatorics behind discriminants of polynomial systems*,
  arXiv:2509.02963 (2025) (source licensed under CC BY 4.0).
-/

open Set Function Set.Notation
open scoped Matroid

/-! ### 1. Greatest-Equal-Rank Closure and Sims–Bonin–de Mier Cyclic-Flat Rank Formula -/

namespace Matroid

@[expose] public section

section FiniteClosureAndCyclicFlat
variable {α : Type*} {M : Matroid α}

/-- In a finite matroid `M`, the closure `M.closure I` of any subset `I ⊆ M.E` is the greatest
subset `J ⊆ M.E` containing `I` of equal rank `M.rk J = M.rk I`. -/
theorem isGreatest_closure_of_finite [M.Finite] {I : Set α} (hI : I ⊆ M.E) :
    IsGreatest {J | I ⊆ J ∧ J ⊆ M.E ∧ M.rk J = M.rk I} (M.closure I) := by
  refine ⟨⟨M.subset_closure I hI, M.closure_subset_ground I, M.rk_closure_eq I⟩,
    fun J ⟨hIJ, hJE, hrk⟩ e heJ ↦ ?_⟩
  refine (mem_closure_iff_rk_insert_eq (M.isRkFinite_set I) (hJE heJ)).mpr ?_
  exact le_antisymm ((M.rk_mono (insert_subset heJ hIJ)).trans_eq hrk)
    (M.rk_mono (subset_insert e I))

/-- Upper bound in the Sims–Bonin–de Mier cyclic-flat rank formula: for any finite matroid `M`,
ground subset `I ⊆ M.E`, and cyclic flat `Z` of `M`, `M.rk I ≤ M.rk Z + (I \ Z).ncard`. -/
theorem rk_le_rk_add_ncard_sdiff_of_isCyclicFlat [M.Finite] {I Z : Set α} (hI : I ⊆ M.E)
    (hZ : M.IsCyclicFlat Z) : M.rk I ≤ M.rk Z + (I \ Z).ncard := by
  have hsub : (Z ∪ I) \ Z = I \ Z := union_sdiff_left
  have hle := (isMatroidRankOn_rk M).le_add_ncard_sdiff (X := Z) (Y := Z ∪ I)
    subset_union_left (union_subset hZ.subset_ground hI) (hsub ▸ (M.set_finite I hI).sdiff)
  rw [hsub] at hle
  exact (M.rk_mono subset_union_right).trans hle

/-- Attainment in the Sims–Bonin–de Mier cyclic-flat rank formula: for every subset `I ⊆ M.E` of a
finite matroid `M`, there exists a bundled cyclic flat `Z : M.CyclicFlat` attaining
`M.rk I = M.rk Z + (I \ Z).ncard`. -/
theorem exists_isCyclicFlat_rk_eq [M.Finite] {I : Set α} (hI : I ⊆ M.E) :
    ∃ Z : M.CyclicFlat, M.rk I = M.rk (Z : Set α) + (I \ (Z : Set α)).ncard := by
  let N : Matroid α := M ↾ I
  have : N.Finite := ⟨M.set_finite I hI⟩
  have hNE : N.E = I := restrict_ground_eq
  let I' : Set α := N.cyclicCore I
  have hI'I : I' ⊆ I := N.cyclicCore_subset I
  have hI'_eq : I' = I \ N.coloops := by
    change N.cyclicCore I = I \ N.coloops; rw [← hNE, N.cyclicCore_ground, hNE]
  have hI'_cyc : M.IsCyclic I' := by
    refine ⟨hI'I.trans hI, Subset.antisymm (M.cyclicCore_subset I') fun e he ↦ ?_⟩
    obtain ⟨C, hCN, hCI, heC⟩ := mem_cyclicCore_iff.mp he
    exact mem_cyclicCore_iff.mpr ⟨C, ((restrict_isCircuit_iff hI).mp hCN).1,
      fun x hxC ↦ mem_cyclicCore_iff.mpr ⟨C, hCN, hCI, hxC⟩, heC⟩
  let Z : M.CyclicFlat := ⟨M.closure I', M.isFlat_closure I', hI'_cyc.closure⟩
  refine ⟨Z, ?_⟩
  have hIZ : I ∩ (Z : Set α) = I' := by
    refine Subset.antisymm (fun e ⟨heI, heZ⟩ ↦ ?_)
      (subset_inter hI'I (M.subset_closure I' (hI'I.trans hI)))
    by_contra heI'
    have heCo : N.IsColoop e := by
      have hnot : ¬ (e ∈ I ∧ e ∉ N.coloops) := by rwa [← mem_sdiff, ← hI'_eq]
      exact not_not.mp fun hn ↦ hnot ⟨heI, hn⟩
    have heNcl : e ∈ N.closure I' := by
      change e ∈ (M ↾ I).closure I'; rw [M.restrict_closure_eq hI'I hI]; exact ⟨heZ, heI⟩
    exact heI' ((isColoop_iff_forall_mem_closure_iff_mem.mp heCo I').mp heNcl)
  have hsdiff : I \ (Z : Set α) = N.coloops := by
    have h1 : I \ (Z : Set α) = I \ (I ∩ (Z : Set α)) := by ext x; simp
    have hCoI : N.coloops ⊆ I := hNE ▸ N.coloops_subset_ground
    rw [h1, hIZ, hI'_eq, sdiff_sdiff_cancel_left hCoI]
  have hdual := N.dual_rk_add_rank N.coloops_subset_ground
  have hCo0 : N✶.rk N.coloops = 0 := by rw [← dual_loops, loops, N✶.rk_closure_eq, N✶.rk_empty]
  rw [hCo0, zero_add] at hdual
  have hrkI : M.rk I = N.rank := by rw [← N.rk_ground, hNE, M.restrict_rk_eq Subset.rfl]
  have hrkZ : M.rk (Z : Set α) = N.rk (N.E \ N.coloops) := by
    change M.rk (M.closure I') = N.rk (N.E \ N.coloops)
    rw [M.rk_closure_eq, hNE, ← hI'_eq, M.restrict_rk_eq hI'I]
  rw [hrkI, hrkZ, hsdiff, hdual]

/-- **Sims–Bonin–de Mier Cyclic-Flat Rank Formula**: in any finite matroid `M`, the rank of every
ground subset `I ⊆ M.E` is given by
`M.rk I = sInf {n | ∃ Z : M.CyclicFlat, n = M.rk Z + (I \ Z).ncard}`. -/
theorem rk_eq_sInf_cyclicFlat [M.Finite] {I : Set α} (hI : I ⊆ M.E) :
    M.rk I = sInf {n | ∃ Z : M.CyclicFlat, n = M.rk (Z : Set α) + (I \ (Z : Set α)).ncard} := by
  obtain ⟨Z₀, hZ₀⟩ := exists_isCyclicFlat_rk_eq hI
  refine le_antisymm (le_csInf ⟨M.rk I, Z₀, hZ₀⟩ ?_) (Nat.sInf_le ⟨Z₀, hZ₀⟩)
  rintro _ ⟨Z, rfl⟩
  exact rk_le_rk_add_ncard_sdiff_of_isCyclicFlat hI Z.isCyclicFlat

/-- Contraction-restriction compatibility of the matroid cyclic core: for `F ⊆ M.E` and
`I ⊆ M.E \ F`, `((M ／ F) ↾ I).cyclicCore I = (M ↾ (I ∪ F)).cyclicCore (I ∪ F) \ F`. -/
theorem contract_restrict_cyclicCore {M : Matroid α} {F I : Set α}
    (hF : F ⊆ M.E) (hI : I ⊆ M.E \ F) :
    ((M ／ F) ↾ I).cyclicCore I = (M ↾ (I ∪ F)).cyclicCore (I ∪ F) \ F := by
  have hIF : I ∪ F ⊆ M.E := union_subset (hI.trans sdiff_subset) hF
  have hdisj : Disjoint F I := disjoint_sdiff_right.mono_right hI
  let N : Matroid α := M ↾ (I ∪ F)
  have hN_del : N = M ＼ (M.E \ (I ∪ F)) := by rw [delete_eq_restrict, sdiff_sdiff_eq_self hIF]
  have hcon_del : (M ／ F) ↾ I = (M ／ F) ＼ ((M.E \ F) \ I) := by
    rw [delete_eq_restrict, contract_ground, sdiff_sdiff_eq_self hI]
  have hEq : (M ／ F) ↾ I = N ／ F := by
    have hs : (M.E \ F) \ I = M.E \ (I ∪ F) := by rw [sdiff_sdiff, union_comm]
    rw [hcon_del, hs, contract_delete_comm M (disjoint_sdiff_right.mono_left subset_union_right),
      ← hN_del]
  have hNE : N.E = I ∪ F := restrict_ground_eq
  have hNFE : (N ／ F).E = I := by
    rw [contract_ground, hNE, union_sdiff_right, hdisj.symm.sdiff_eq_left]
  have hNcyc : N.cyclicCore (I ∪ F) = (I ∪ F) \ N.coloops := by
    rw [← hNE, N.cyclicCore_ground, hNE]
  have hNFcyc : (N ／ F).cyclicCore I = I \ (N ／ F).coloops := by
    rw [← hNFE, (N ／ F).cyclicCore_ground, hNFE]
  rw [hEq, hNFcyc, contract_coloops_eq]; change _ = N.cyclicCore (I ∪ F) \ F; rw [hNcyc]
  ext e; simp only [mem_sdiff, mem_union]
  exact ⟨fun ⟨heI, hnCo⟩ ↦
      ⟨⟨Or.inl heI, fun hCo ↦ hnCo ⟨hCo, fun heF ↦ hdisj.le_bot ⟨heF, heI⟩⟩⟩,
        fun heF ↦ hdisj.le_bot ⟨heF, heI⟩⟩,
    fun ⟨⟨heIF, hnCo⟩, hnF⟩ ↦ ⟨heIF.resolve_right hnF, fun h ↦ hnCo h.1⟩⟩

end FiniteClosureAndCyclicFlat

end

end Matroid

/-! ### 2. Greatest-Equal-Rank Closure and Bundled Polymatroid Flats -/

namespace Polymatroid

@[expose] public section

section Flats
variable {α β : Type*} {P : Polymatroid α} {Q : Polymatroid β}

/-- The polymatroid closure `P.closure I` of any ground subset `I ⊆ P.E` is the greatest subset
`J ⊆ P.E` containing `I` of equal rank `P.rk J = P.rk I`. -/
theorem isGreatest_closure (P : Polymatroid α) {I : Set α} (hI : I ⊆ P.E) :
    IsGreatest {J | I ⊆ J ∧ J ⊆ P.E ∧ P.rk J = P.rk I} (P.closure I) :=
  ⟨⟨P.subset_closure_of_subset hI, P.closure_subset_ground I, P.rk_closure I⟩,
    fun _ ⟨hIJ, hJE, hrk⟩ e heJ ↦ ⟨hJE heJ, le_antisymm
      ((P.rk_mono (insert_subset heJ hIJ)).trans_eq hrk) (P.rk_mono (subset_insert e I))⟩⟩

/-- A subset `F : Set α` is a flat of `P` if `F ⊆ P.E` and `P.closure F = F`. -/
def IsFlat (P : Polymatroid α) (F : Set α) : Prop := F ⊆ P.E ∧ P.closure F = F

/-- Unfolded definition of `Polymatroid.IsFlat`. -/
lemma isFlat_def (P : Polymatroid α) (F : Set α) :
    P.IsFlat F ↔ F ⊆ P.E ∧ P.closure F = F := Iff.rfl

lemma IsFlat.subset_ground {F : Set α} (h : P.IsFlat F) : F ⊆ P.E := h.1

lemma IsFlat.closure_eq {F : Set α} (h : P.IsFlat F) : P.closure F = F := h.2

lemma isFlat_iff_closure_eq {F : Set α} : P.IsFlat F ↔ P.closure F = F :=
  ⟨IsFlat.closure_eq, fun h ↦ ⟨h ▸ P.closure_subset_ground F, h⟩⟩

/-- The closure `P.closure X` of any set `X` is a flat of `P`. -/
@[simp] lemma isFlat_closure (P : Polymatroid α) (X : Set α) : P.IsFlat (P.closure X) :=
  ⟨P.closure_subset_ground X, P.closure_closure X⟩

/-- The ground set `P.E` is always a flat of `P`. -/
@[simp] lemma isFlat_ground (P : Polymatroid α) : P.IsFlat P.E := ⟨Subset.rfl, P.closure_ground⟩

/-- Binary intersection of two flats of `P` is a flat of `P`. -/
lemma IsFlat.inter {F₁ F₂ : Set α} (h₁ : P.IsFlat F₁) (h₂ : P.IsFlat F₂) :
    P.IsFlat (F₁ ∩ F₂) := by
  have hsub : F₁ ∩ F₂ ⊆ P.E := inter_subset_left.trans h₁.subset_ground
  refine ⟨hsub, Subset.antisymm ?_ (P.subset_closure_of_subset hsub)⟩
  exact subset_inter ((P.closure_mono inter_subset_left).trans_eq h₁.closure_eq)
    ((P.closure_mono inter_subset_right).trans_eq h₂.closure_eq)

/-- Arbitrary intersection of flats of `P` inside `P.E` is a flat of `P`. -/
lemma IsFlat.biInter {ι : Type*} {s : Set ι} {Fs : ι → Set α}
    (hs : ∀ i ∈ s, P.IsFlat (Fs i)) : P.IsFlat (P.E ∩ ⋂ i ∈ s, Fs i) := by
  refine ⟨inter_subset_left, Subset.antisymm ?_ (P.subset_closure_of_subset inter_subset_left)⟩
  refine subset_inter (P.closure_subset_ground _) (subset_iInter₂ fun i hi ↦ ?_)
  exact (P.closure_mono (inter_subset_right.trans (biInter_subset_of_mem hi))).trans_eq
    (hs i hi).closure_eq

/-- Polymatroid isomorphisms preserve flats on subsets of `P.E`. -/
lemma Iso.isFlat_image_iff (e : P.Iso Q) {F : Set α} (hF : F ⊆ P.E) :
    Q.IsFlat (e.image F) ↔ P.IsFlat F := by
  rw [isFlat_iff_closure_eq, isFlat_iff_closure_eq, e.closure_image]
  exact ⟨fun h ↦ by rw [← e.symm_image_image (P.closure_subset_ground F), h,
    e.symm_image_image hF], fun h ↦ by rw [h]⟩

/-- A bundled flat of a polymatroid `P`: a subset of `P.E` closed under `P.closure`. -/
structure Flat (P : Polymatroid α) where
  /-- The underlying subset of `P.E`. -/
  carrier : Set α
  /-- Proof that `carrier` is a flat of `P`. -/
  isFlat : P.IsFlat carrier

namespace Flat

/-- `SetLike` structure on `P.Flat` by inclusion in `Set α`. -/
instance instSetLike : SetLike P.Flat α where
  coe := Flat.carrier
  coe_injective F₁ F₂ h := by cases F₁; cases F₂; congr

/-- Partial order on `P.Flat` ordered by set inclusion. -/
instance instPartialOrder : PartialOrder P.Flat := .ofSetLike P.Flat

@[simp, grind =] lemma mem_carrier {F : P.Flat} {e : α} : e ∈ F.carrier ↔ e ∈ (F : Set α) := Iff.rfl

@[simp, norm_cast] lemma coe_mk (F : Set α) (hF : P.IsFlat F) :
    ((⟨F, hF⟩ : P.Flat) : Set α) = F := rfl

@[simp, grind =] lemma mem_mk {F : Set α} {hF : P.IsFlat F} {e : α} :
    e ∈ (⟨F, hF⟩ : P.Flat) ↔ e ∈ F := Iff.rfl

/-- Extensionality for bundled flats of `P`. -/
@[ext] theorem ext {F₁ F₂ : P.Flat} (h : ∀ e, e ∈ F₁ ↔ e ∈ F₂) : F₁ = F₂ := SetLike.ext h

lemma coe_isFlat (F : P.Flat) : P.IsFlat (F : Set α) := F.isFlat

lemma subset_ground (F : P.Flat) : (F : Set α) ⊆ P.E := F.isFlat.subset_ground

@[simp] lemma inter_ground_coe (F : P.Flat) : (F : Set α) ∩ P.E = F :=
  inter_eq_self_of_subset_left F.subset_ground

@[simp] lemma ground_inter_coe (F : P.Flat) : P.E ∩ (F : Set α) = F :=
  inter_eq_self_of_subset_right F.subset_ground

@[simp] lemma closure_coe (F : P.Flat) : P.closure (F : Set α) = F := F.isFlat.closure_eq

/-- Every polymatroid `P` has only finitely many flats. -/
instance instFinite (P : Polymatroid α) : Finite P.Flat :=
  let _ : Finite {S : Set α | S ⊆ P.E} := P.finite_ground.finite_subsets.to_subtype
  Finite.of_injective (fun F : P.Flat ↦ (⟨F, F.subset_ground⟩ : {S : Set α | S ⊆ P.E}))
    fun _ _ h ↦ SetLike.coe_injective (Subtype.mk.inj h)

/-- Bundled flat `P.closure X` generated by `X : Set α`. -/
def ofClosure (P : Polymatroid α) (X : Set α) : P.Flat := ⟨P.closure X, P.isFlat_closure X⟩

lemma ofClosure_def (P : Polymatroid α) (X : Set α) :
    ofClosure P X = ⟨P.closure X, P.isFlat_closure X⟩ := rfl

@[simp, norm_cast, grind =] lemma coe_ofClosure (P : Polymatroid α) (X : Set α) :
    ((ofClosure P X : P.Flat) : Set α) = P.closure X := rfl

@[simp, grind =] lemma mem_ofClosure {X : Set α} {e : α} :
    e ∈ ofClosure P X ↔ e ∈ P.closure X := Iff.rfl

@[simp] lemma ofClosure_coe (F : P.Flat) : ofClosure P (F : Set α) = F :=
  SetLike.coe_injective F.closure_coe

@[simp] lemma ofClosure_inter_ground (P : Polymatroid α) (X : Set α) :
    ofClosure P (X ∩ P.E) = ofClosure P X := SetLike.coe_injective (P.closure_inter_ground X)

@[simp] lemma ofClosure_le_iff {X : Set α} {F : P.Flat} :
    ofClosure P X ≤ F ↔ X ∩ P.E ⊆ F :=
  ⟨fun h ↦ (P.closure_inter_ground X ▸ P.subset_closure_of_subset inter_subset_right).trans h,
    fun h ↦ by
      rw [← SetLike.coe_subset_coe, coe_ofClosure, ← P.closure_inter_ground X, ← F.closure_coe]
      exact P.closure_mono h⟩

/-- Complete lattice structure on `P.Flat`: `⊥` is `P.closure ∅`, `⊤` is `P.E`, meets are
intersections, and joins are closures of unions. -/
instance instCompleteLattice : CompleteLattice P.Flat where
  sup F₁ F₂ := ⟨P.closure ((F₁ : Set α) ∪ F₂), P.isFlat_closure _⟩
  le_sup_left F₁ F₂ := subset_union_left.trans
    (P.subset_closure_of_subset (union_subset F₁.subset_ground F₂.subset_ground))
  le_sup_right F₁ F₂ := subset_union_right.trans
    (P.subset_closure_of_subset (union_subset F₁.subset_ground F₂.subset_ground))
  sup_le _ _ F₃ h₁ h₂ := by
    change P.closure _ ⊆ (F₃ : Set α)
    rw [← F₃.closure_coe]; exact P.closure_mono (union_subset h₁ h₂)
  inf F₁ F₂ := ⟨(F₁ : Set α) ∩ F₂, F₁.isFlat.inter F₂.isFlat⟩
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ h₁ h₂ := subset_inter h₁ h₂
  sSup S := ⟨P.closure (⋃ F ∈ S, (F : Set α)), P.isFlat_closure _⟩
  isLUB_sSup _ :=
    ⟨fun _ hF ↦ (subset_biUnion_of_mem (u := fun G : P.Flat ↦ (G : Set α)) hF).trans
        (P.subset_closure_of_subset (iUnion₂_subset fun G _ ↦ G.subset_ground)),
      fun G hG ↦ by
        change P.closure _ ⊆ (G : Set α)
        rw [← G.closure_coe]; exact P.closure_mono (iUnion₂_subset fun _ hF ↦ hG hF)⟩
  sInf S := ⟨P.E ∩ ⋂ F ∈ S, (F : Set α), IsFlat.biInter fun F _ ↦ F.isFlat⟩
  isGLB_sInf _ :=
    ⟨fun _ hF ↦ inter_subset_right.trans (biInter_subset_of_mem hF),
      fun G hG ↦ subset_inter G.subset_ground (subset_iInter₂ fun _ hF ↦ hG hF)⟩
  top := ⟨P.E, P.isFlat_ground⟩
  le_top F := F.subset_ground
  bot := ⟨P.closure ∅, P.isFlat_closure ∅⟩
  bot_le F := (P.closure_mono (empty_subset (F : Set α))).trans_eq F.closure_coe

/-- Inhabited instance on `P.Flat` with default element `⊥` (`P.closure ∅`). -/
instance instInhabited : Inhabited P.Flat := ⟨⊥⟩

@[simp, norm_cast] lemma coe_bot : ((⊥ : P.Flat) : Set α) = P.closure ∅ := rfl

@[simp, norm_cast] lemma coe_top : ((⊤ : P.Flat) : Set α) = P.E := rfl

@[simp, norm_cast] lemma coe_sup (F₁ F₂ : P.Flat) :
    ((F₁ ⊔ F₂ : P.Flat) : Set α) = P.closure ((F₁ : Set α) ∪ F₂) := rfl

@[simp, norm_cast] lemma coe_inf (F₁ F₂ : P.Flat) :
    ((F₁ ⊓ F₂ : P.Flat) : Set α) = (F₁ : Set α) ∩ F₂ := rfl

@[simp, norm_cast] lemma coe_sSup (S : Set P.Flat) :
    ((sSup S : P.Flat) : Set α) = P.closure (⋃ F ∈ S, (F : Set α)) := rfl

@[simp, norm_cast] lemma coe_sInf (S : Set P.Flat) :
    ((sInf S : P.Flat) : Set α) = P.E ∩ ⋂ F ∈ S, (F : Set α) := rfl

end Flat
end Flats

/-! ### 3. Polymatroid Defect -/

section Defect
variable {α β : Type*} {P : Polymatroid α} {Q : Polymatroid β}

/-- The integer defect `P.defect X = P.intRk X - ((X ∩ P.E).ncard : ℤ)` measuring the rank surplus
or deficit of `X` relative to its ground cardinality. -/
noncomputable def defect (P : Polymatroid α) (X : Set α) : ℤ :=
  P.intRk X - ((X ∩ P.E).ncard : ℤ)

/-- Unfolded definition of `Polymatroid.defect`. -/
lemma defect_def (P : Polymatroid α) (X : Set α) :
    P.defect X = P.intRk X - ((X ∩ P.E).ncard : ℤ) := rfl

@[simp] lemma defect_empty (P : Polymatroid α) : P.defect ∅ = 0 := by simp [defect_def]

@[simp] lemma defect_inter_ground (P : Polymatroid α) (X : Set α) :
    P.defect (X ∩ P.E) = P.defect X := by
  rw [defect_def, defect_def, P.intRk_inter_ground, inter_assoc, inter_self]

/-- On ground subsets `X ⊆ P.E`, `P.defect X = (P.rk X : ℤ) - (X.ncard : ℤ)`. -/
lemma defect_of_subset {X : Set α} (hX : X ⊆ P.E) :
    P.defect X = (P.rk X : ℤ) - (X.ncard : ℤ) := by
  rw [defect_def, P.intRk_def, inter_eq_self_of_subset_left hX]

/-- Submodularity of polymatroid defect on ground subsets `X, Y ⊆ P.E`. -/
theorem defect_inter_add_defect_union_le (P : Polymatroid α) {X Y : Set α}
    (hX : X ⊆ P.E) (hY : Y ⊆ P.E) :
    P.defect (X ∩ Y) + P.defect (X ∪ Y) ≤ P.defect X + P.defect Y := by
  have hcard := ncard_union_add_ncard_inter X Y (P.finite_ground.subset hX)
    (P.finite_ground.subset hY)
  have hsub := P.rk_submod X Y
  rw [defect_of_subset (inter_subset_left.trans hX), defect_of_subset (union_subset hX hY),
    defect_of_subset hX, defect_of_subset hY]; omega

/-- Exact union-defect identity subtracting the submodular rank slack on `X, Y ⊆ P.E`. -/
theorem defect_union_eq (P : Polymatroid α) {X Y : Set α} (hX : X ⊆ P.E) (hY : Y ⊆ P.E) :
    P.defect (X ∪ Y) =
      P.defect X + P.defect Y - P.defect (X ∩ Y) -
        (P.intRk X + P.intRk Y - P.intRk (X ∪ Y) - P.intRk (X ∩ Y)) := by
  have hcard := ncard_union_add_ncard_inter X Y (P.finite_ground.subset hX)
    (P.finite_ground.subset hY)
  rw [defect_of_subset (union_subset hX hY), defect_of_subset hX, defect_of_subset hY,
    defect_of_subset (inter_subset_left.trans hX), P.intRk_def, P.intRk_def, P.intRk_def,
    P.intRk_def]; omega

/-- Restriction preserves `defect` on subsets of `P.E ∩ R`. -/
lemma restrict_defect_of_subset {R X : Set α} (hX : X ⊆ P.E ∩ R) :
    (P.restrict R).defect X = P.defect X := by
  rw [defect_of_subset (P := P.restrict R) (by rwa [restrict_ground]),
    defect_of_subset (hX.trans inter_subset_left), P.restrict_rk_of_subset hX]

/-- Deletion preserves `defect` on subsets of `P.E \ D`. -/
lemma delete_defect_of_subset {D X : Set α} (hX : X ⊆ P.E \ D) :
    (P.delete D).defect X = P.defect X := by
  rw [defect_of_subset (P := P.delete D) (by rwa [delete_ground]),
    defect_of_subset (hX.trans sdiff_subset), P.delete_rk_of_subset hX]

/-- Contraction defect formula on disjoint ground subsets: for `S ⊆ P.E` and `X ⊆ P.E \ S`,
`(P.contract S).defect X = P.defect (X ∪ S) - P.defect S`. -/
theorem contract_defect_of_subset {S X : Set α} (hS : S ⊆ P.E) (hX : X ⊆ P.E \ S) :
    (P.contract S).defect X = P.defect (X ∪ S) - P.defect S := by
  have hXE : X ⊆ P.E := hX.trans sdiff_subset
  have hdisj : Disjoint X S := disjoint_sdiff_left.mono_left hX
  have hcard := ncard_union_eq hdisj (P.finite_ground.subset hXE) (P.finite_ground.subset hS)
  have hrk := P.contract_rk_add_rk S X
  rw [defect_of_subset (P := P.contract S) (by rwa [contract_ground]),
    defect_of_subset (union_subset hXE hS), defect_of_subset hS]; omega

/-- Contraction defect formula for nested ground subsets `S ⊆ J ⊆ P.E`:
`(P.contract S).defect (J \ S) = P.defect J - P.defect S`. -/
theorem contract_defect_sdiff {S J : Set α} (hSJ : S ⊆ J) (hJE : J ⊆ P.E) :
    (P.contract S).defect (J \ S) = P.defect J - P.defect S := by
  rw [contract_defect_of_subset (hSJ.trans hJE) (sdiff_subset_sdiff_left hJE),
    sdiff_union_of_subset hSJ]

@[simp] lemma Iso.defect_image (e : P.Iso Q) (X : Set α) :
    Q.defect (e.image X) = P.defect X := by
  rw [defect_def, defect_def, intRk_def, intRk_def, e.rk_image, ← e.image_inter_ground X,
    inter_eq_self_of_subset_left (e.image_subset_ground _), e.ncard_image inter_subset_right]

end Defect

end

/-! ### 4. Ground-Set Induced Matroid and Minor Compatibility -/

public section

section InducedMatroid
variable {α β : Type*} {P : Polymatroid α} {Q : Polymatroid β}

private noncomputable def inducedRankFun (P : Polymatroid α) (X : Set α) : ℕ :=
  sInf {n | ∃ A ⊆ P.E, n = P.rk A + (X \ A).ncard}

private lemma inducedRankFun_nonempty (P : Polymatroid α) (X : Set α) :
    {n | ∃ A ⊆ P.E, n = P.rk A + (X \ A).ncard}.Nonempty :=
  ⟨X.ncard, ∅, empty_subset _, by simp⟩

private lemma inducedRankFun_le (P : Polymatroid α) (X : Set α) {A : Set α} (hA : A ⊆ P.E) :
    inducedRankFun P X ≤ P.rk A + (X \ A).ncard := Nat.sInf_le ⟨A, hA, rfl⟩

private lemma exists_subset_inducedRankFun_eq (P : Polymatroid α) (X : Set α) :
    ∃ A ⊆ P.E, inducedRankFun P X = P.rk A + (X \ A).ncard :=
  Nat.sInf_mem (inducedRankFun_nonempty P X)

private lemma isMatroidRankOn_inducedRankFun (P : Polymatroid α) :
    Matroid.IsMatroidRankOn P.E (inducedRankFun P) := by
  refine ⟨Nat.eq_zero_of_le_zero <| by simpa using inducedRankFun_le P ∅ (empty_subset P.E),
    fun X hXE x _ ↦ ⟨?_, ?_⟩, fun X hXE Y hYE ↦ ?_⟩
  · obtain ⟨A, hAE, hEq⟩ := exists_subset_inducedRankFun_eq P (insert x X)
    rw [hEq]
    exact (inducedRankFun_le P X hAE).trans <| Nat.add_le_add_left
      (ncard_le_ncard (sdiff_subset_sdiff_left (subset_insert x X))
        ((P.finite_ground.subset hXE).insert x).sdiff) (P.rk A)
  · obtain ⟨A, hAE, hEq⟩ := exists_subset_inducedRankFun_eq P X
    rw [hEq, add_assoc]
    refine (inducedRankFun_le P (insert x X) hAE).trans (Nat.add_le_add_left ?_ (P.rk A))
    have hsub : insert x X \ A ⊆ insert x (X \ A) :=
      fun _ ⟨hx, hnx⟩ ↦ hx.elim Or.inl fun hxX ↦ Or.inr ⟨hxX, hnx⟩
    exact (ncard_le_ncard hsub ((P.finite_ground.subset hXE).sdiff.insert x)).trans
      (ncard_insert_le _ _)
  · obtain ⟨A, hAE, hAeq⟩ := exists_subset_inducedRankFun_eq P X
    obtain ⟨B, hBE, hBeq⟩ := exists_subset_inducedRankFun_eq P Y
    have h1 := inducedRankFun_le P (X ∩ Y) (inter_subset_left.trans hAE : A ∩ B ⊆ P.E)
    have h2 := inducedRankFun_le P (X ∪ Y) (union_subset hAE hBE)
    have hsub := P.rk_submod A B
    let S₁ := (X ∩ Y) \ (A ∩ B); let S₂ := (X ∪ Y) \ (A ∪ B)
    let U := X \ A; let V := Y \ B
    have hUfin : U.Finite := (P.finite_ground.subset hXE).sdiff
    have hVfin : V.Finite := (P.finite_ground.subset hYE).sdiff
    have hcap : S₁ ∩ S₂ ⊆ U ∩ V := fun p ⟨⟨⟨hpX, hpY⟩, _⟩, ⟨_, hnp⟩⟩ ↦
      ⟨⟨hpX, fun h ↦ hnp (Or.inl h)⟩, ⟨hpY, fun h ↦ hnp (Or.inr h)⟩⟩
    have hcup : S₁ ∪ S₂ ⊆ U ∪ V := fun p hp ↦ by
      rcases hp with ⟨⟨hpX, hpY⟩, hnp⟩ | ⟨hpXY, hnp⟩
      · exact (em (p ∈ A)).elim (fun hA ↦ Or.inr ⟨hpY, fun hB ↦ hnp ⟨hA, hB⟩⟩)
          fun hA ↦ Or.inl ⟨hpX, hA⟩
      · exact hpXY.elim (fun hpX ↦ Or.inl ⟨hpX, fun hA ↦ hnp (Or.inl hA)⟩)
          fun hpY ↦ Or.inr ⟨hpY, fun hB ↦ hnp (Or.inr hB)⟩
    have hcardS := ncard_union_add_ncard_inter S₁ S₂
      ((P.finite_ground.subset hXE).inter_of_left Y).sdiff
      ((P.finite_ground.subset hXE).union (P.finite_ground.subset hYE)).sdiff
    have hcardUV := ncard_union_add_ncard_inter U V hUfin hVfin
    have hle1 := ncard_le_ncard hcup (hUfin.union hVfin)
    have hle2 := ncard_le_ncard hcap (hUfin.inter_of_left V)
    dsimp only [S₁, S₂, U, V] at hcardS hcardUV hle1 hle2; omega

/-- The ground-set matroid `P.inducedMatroid` induced by `P` on `P.E`, with subset rank
`r(X) = min {P.rk A + (X \ A).ncard | A ⊆ P.E}` for `X ⊆ P.E` and independent sets
`{I ⊆ P.E | ∀ J ⊆ I, J.ncard ≤ P.rk J}`. -/
noncomputable def inducedMatroid (P : Polymatroid α) : Matroid α :=
  Matroid.ofSubmodularRank P.finite_ground (inducedRankFun P) (isMatroidRankOn_inducedRankFun P)

/-- Ground set of `P.inducedMatroid`. -/
@[simp, grind =] lemma inducedMatroid_ground (P : Polymatroid α) :
    P.inducedMatroid.E = P.E := by rfl

/-- The ground-set induced matroid of any polymatroid is finite. -/
instance instFiniteInducedMatroid (P : Polymatroid α) : P.inducedMatroid.Finite :=
  ⟨P.finite_ground⟩

/-- Subset-rank `sInf` formula for `P.inducedMatroid` over all `A ⊆ P.E`. -/
theorem inducedMatroid_rk_eq_sInf (P : Polymatroid α) {X : Set α} (hX : X ⊆ P.E) :
    P.inducedMatroid.rk X = sInf {n | ∃ A ⊆ P.E, n = P.rk A + (X \ A).ncard} :=
  Matroid.ofSubmodularRank_rk_eq hX

/-- Upper bound `P.inducedMatroid.rk X ≤ P.rk A + (X \ A).ncard` for `X, A ⊆ P.E`. -/
theorem inducedMatroid_rk_le (P : Polymatroid α) {X A : Set α} (hX : X ⊆ P.E) (hA : A ⊆ P.E) :
    P.inducedMatroid.rk X ≤ P.rk A + (X \ A).ncard := by
  rw [inducedMatroid_rk_eq_sInf P hX]; exact inducedRankFun_le P X hA

/-- Attainment of `P.inducedMatroid.rk X` by a subset `A ⊆ P.E`. -/
theorem exists_subset_inducedMatroid_rk_eq (P : Polymatroid α) {X : Set α} (hX : X ⊆ P.E) :
    ∃ A ⊆ P.E, P.inducedMatroid.rk X = P.rk A + (X \ A).ncard := by
  rw [inducedMatroid_rk_eq_sInf P hX]; exact exists_subset_inducedRankFun_eq P X

/-- Attainment of `P.inducedMatroid.rk X` by a subset `A ⊆ X` whenever `X ⊆ P.E`. -/
theorem exists_subset_of_subset_inducedMatroid_rk_eq (P : Polymatroid α) {X : Set α}
    (hX : X ⊆ P.E) : ∃ A ⊆ X, P.inducedMatroid.rk X = P.rk A + (X \ A).ncard := by
  obtain ⟨B, _, hBeq⟩ := exists_subset_inducedMatroid_rk_eq P hX
  refine ⟨X ∩ B, inter_subset_left,
    le_antisymm (inducedMatroid_rk_le P hX (inter_subset_left.trans hX)) ?_⟩
  have hs : X \ (X ∩ B) = X \ B := by ext e; simp only [mem_sdiff, mem_inter_iff]; tauto
  rw [hBeq, hs]
  exact Nat.add_le_add_right (P.rk_mono inter_subset_right) _

/-- Subset-rank `sInf` formula for `P.inducedMatroid` restricted to `A ⊆ X`. -/
theorem inducedMatroid_rk_eq_sInf_subset (P : Polymatroid α) {X : Set α} (hX : X ⊆ P.E) :
    P.inducedMatroid.rk X = sInf {n | ∃ A ⊆ X, n = P.rk A + (X \ A).ncard} := by
  obtain ⟨A₀, hA₀X, hA₀⟩ := exists_subset_of_subset_inducedMatroid_rk_eq P hX
  refine le_antisymm (le_csInf ⟨P.inducedMatroid.rk X, A₀, hA₀X, hA₀⟩ ?_)
    (Nat.sInf_le ⟨A₀, hA₀X, hA₀⟩)
  rintro _ ⟨A, hAX, rfl⟩
  exact inducedMatroid_rk_le P hX (hAX.trans hX)

/-- Unconditional upper bound `P.inducedMatroid.rk X ≤ P.rk X` for every set `X : Set α`. -/
theorem inducedMatroid_rk_le_rk (P : Polymatroid α) (X : Set α) :
    P.inducedMatroid.rk X ≤ P.rk X := by
  rw [← Matroid.rk_inter_ground, inducedMatroid_ground, ← P.rk_inter_ground X]
  simpa using inducedMatroid_rk_le P (X := X ∩ P.E) (A := X ∩ P.E)
    inter_subset_right inter_subset_right

/-- Hall–Rado cardinality characterization of independence in `P.inducedMatroid`: `I` is
independent iff `I ⊆ P.E` and `J.ncard ≤ P.rk J` for every `J ⊆ I`. -/
theorem inducedMatroid_indep_iff_ncard_le_rk (P : Polymatroid α) {I : Set α} :
    P.inducedMatroid.Indep I ↔ I ⊆ P.E ∧ ∀ J ⊆ I, J.ncard ≤ P.rk J := by
  rw [inducedMatroid, Matroid.ofSubmodularRank_indep_iff]
  refine and_congr_right fun hIE ↦ ?_
  have hIfin : I.Finite := P.finite_ground.subset hIE
  refine ⟨fun hEq J hJI ↦ ?_, fun hall ↦ le_antisymm ?_ ?_⟩
  · have hle := inducedRankFun_le P I (hJI.trans hIE)
    have hcard := ncard_sdiff_add_ncard_of_subset hJI hIfin
    omega
  · simpa using inducedRankFun_le P I (empty_subset P.E)
  · obtain ⟨J, hJI, hJeq⟩ := exists_subset_of_subset_inducedMatroid_rk_eq P hIE
    rw [inducedMatroid_rk_eq_sInf P hIE] at hJeq
    have hcard := ncard_sdiff_add_ncard_of_subset hJI hIfin
    have hJle := hall J hJI
    dsimp only [inducedRankFun]; omega

/-- Defect characterization of independence in `P.inducedMatroid`: `I` is independent iff
`I ⊆ P.E` and `0 ≤ P.defect J` for every `J ⊆ I`. -/
@[simp, grind =] theorem inducedMatroid_indep_iff (P : Polymatroid α) {I : Set α} :
    P.inducedMatroid.Indep I ↔ I ⊆ P.E ∧ ∀ J ⊆ I, 0 ≤ P.defect J := by
  rw [inducedMatroid_indep_iff_ncard_le_rk]
  refine and_congr_right fun hIE ↦ forall₂_congr fun J hJI ↦ ?_
  rw [defect_of_subset (hJI.trans hIE)]; omega

/-- Defect characterization of dependence in `P.inducedMatroid`: `D` is dependent iff `D ⊆ P.E`
and some subset `J ⊆ D` has strictly negative defect `P.defect J < 0`. -/
theorem inducedMatroid_dep_iff (P : Polymatroid α) {D : Set α} :
    P.inducedMatroid.Dep D ↔ D ⊆ P.E ∧ ∃ J ⊆ D, P.defect J < 0 := by
  rw [Matroid.dep_iff, inducedMatroid_ground, inducedMatroid_indep_iff]
  push Not
  exact ⟨fun ⟨hnot, hDE⟩ ↦ ⟨hDE, hnot hDE⟩, fun ⟨hDE, J, hJD, hlt⟩ ↦ ⟨fun _ ↦ ⟨J, hJD, hlt⟩, hDE⟩⟩

/-- Loops of `P.inducedMatroid` coincide with polymatroid loops of `P`. -/
@[simp] theorem inducedMatroid_isLoop_iff (P : Polymatroid α) {e : α} :
    P.inducedMatroid.IsLoop e ↔ P.IsLoop e := by
  rw [← Matroid.singleton_dep, inducedMatroid_dep_iff, singleton_subset_iff, isLoop_def]
  refine and_congr_right fun heE ↦ ⟨fun ⟨J, hJe, hlt⟩ ↦ ?_, fun hrk0 ↦ ⟨{e}, Subset.rfl, ?_⟩⟩
  · rcases subset_singleton_iff_eq.mp hJe with rfl | rfl
    · simp at hlt
    · rw [defect_of_subset (singleton_subset_iff.mpr heE), ncard_singleton] at hlt; omega
  · rw [defect_of_subset (singleton_subset_iff.mpr heE), hrk0, ncard_singleton]; omega

/-- The loop flat `P.inducedMatroid.loops` equals the polymatroid closure `P.closure ∅`. -/
@[simp] theorem inducedMatroid_loops (P : Polymatroid α) :
    P.inducedMatroid.loops = P.closure ∅ := by
  ext e
  rw [← Matroid.isLoop_iff, inducedMatroid_isLoop_iff, isLoop_def, mem_closure_iff,
    insert_empty_eq, P.rk_empty]

/-- Restriction commutes with `inducedMatroid`:
`(P.restrict R).inducedMatroid = P.inducedMatroid ↾ (P.E ∩ R)`. -/
theorem restrict_inducedMatroid (P : Polymatroid α) (R : Set α) :
    (P.restrict R).inducedMatroid = P.inducedMatroid ↾ (P.E ∩ R) := by
  refine Matroid.ext_indep (by simp) fun I hI ↦ ?_
  rw [inducedMatroid_ground, restrict_ground] at hI
  rw [inducedMatroid_indep_iff, Matroid.restrict_indep_iff, inducedMatroid_indep_iff,
    restrict_ground, and_iff_right hI, and_iff_left hI, and_iff_right (hI.trans inter_subset_left)]
  exact forall₂_congr fun J hJI ↦ by rw [restrict_defect_of_subset (hJI.trans hI)]

/-- Restriction to `R ⊆ P.E` commutes with `inducedMatroid`:
`(P.restrict R).inducedMatroid = P.inducedMatroid ↾ R`. -/
theorem restrict_inducedMatroid_of_subset (P : Polymatroid α) {R : Set α} (hR : R ⊆ P.E) :
    (P.restrict R).inducedMatroid = P.inducedMatroid ↾ R := by
  rw [restrict_inducedMatroid, inter_eq_self_of_subset_right hR]

/-- Deletion commutes with `inducedMatroid`:
`(P.delete D).inducedMatroid = P.inducedMatroid ＼ D`. -/
theorem delete_inducedMatroid (P : Polymatroid α) (D : Set α) :
    (P.delete D).inducedMatroid = P.inducedMatroid ＼ D := by
  refine Matroid.ext_indep (by simp) fun I hI ↦ ?_
  rw [inducedMatroid_ground, delete_ground] at hI
  have hdisj : Disjoint I D := disjoint_sdiff_left.mono_left hI
  rw [inducedMatroid_indep_iff, Matroid.delete_indep_iff, inducedMatroid_indep_iff,
    delete_ground, and_iff_right hI, and_iff_left hdisj, and_iff_right (hI.trans sdiff_subset)]
  exact forall₂_congr fun J hJI ↦ by rw [delete_defect_of_subset (hJI.trans hI)]

/-- Contraction commutes with `inducedMatroid` at any subset `S ⊆ P.E` on which the induced
matroid rank agrees with the polymatroid rank (`P.inducedMatroid.rk S = P.rk S`). -/
theorem contract_inducedMatroid_of_rk_eq (P : Polymatroid α) {S : Set α} (hS : S ⊆ P.E)
    (hrk : P.inducedMatroid.rk S = P.rk S) :
    (P.contract S).inducedMatroid = P.inducedMatroid ／ S := by
  have hE : (P.contract S).inducedMatroid.E = (P.inducedMatroid ／ S).E := by simp
  refine Matroid.ext_indep hE fun I hI ↦ ?_
  rw [inducedMatroid_ground, contract_ground] at hI
  have hIfin : I.Finite := P.finite_ground.subset (hI.trans sdiff_subset)
  rw [← ((P.contract S).inducedMatroid).nullity_eq_zero_iff_indep (by simpa using hI) hIfin,
    ← (P.inducedMatroid ／ S).nullity_eq_zero_iff_indep (by simpa using hI) hIfin,
    Matroid.nullity_def, Matroid.nullity_def, hE]
  suffices hEq : (P.contract S).inducedMatroid.rk I = (P.inducedMatroid ／ S).rk I by rw [hEq]
  have hadd := P.inducedMatroid.contract_rk_add_rk_eq S I
  rw [hrk] at hadd
  have hISE : I ∪ S ⊆ P.E := union_subset (hI.trans sdiff_subset) hS
  have hdisjIS : Disjoint I S := disjoint_sdiff_left.mono_left hI
  have hI_con : I ⊆ (P.contract S).E := by rwa [contract_ground]
  have hle1 : P.inducedMatroid.rk (I ∪ S) ≤ (P.contract S).inducedMatroid.rk I + P.rk S := by
    obtain ⟨A, hA, hAeq⟩ := (P.contract S).exists_subset_inducedMatroid_rk_eq hI_con
    rw [contract_ground] at hA
    have hAS : A ∪ S ⊆ P.E := union_subset (hA.trans sdiff_subset) hS
    have h := P.inducedMatroid_rk_le hISE hAS
    have hsdiff : (I ∪ S) \ (A ∪ S) = I \ A := by
      ext e; simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨he, hn⟩ ↦ ⟨he.resolve_right (fun h ↦ hn (Or.inr h)), fun h ↦ hn (Or.inl h)⟩,
        fun ⟨heI, hnA⟩ ↦ ⟨Or.inl heI, fun h ↦ h.elim hnA (fun heS ↦ hdisjIS.le_bot ⟨heI, heS⟩)⟩⟩
    rw [hsdiff, ← P.contract_rk_add_rk S A] at h; rw [hAeq]; omega
  have hle2 : (P.contract S).inducedMatroid.rk I + P.rk S ≤ P.inducedMatroid.rk (I ∪ S) := by
    obtain ⟨B, hBE, hBeq⟩ := P.exists_subset_inducedMatroid_rk_eq hISE
    have hBS : B \ S ⊆ (P.contract S).E := by
      rw [contract_ground]; exact sdiff_subset_sdiff_left hBE
    have h1 := (P.contract S).inducedMatroid_rk_le hI_con hBS
    have hc : (P.contract S).rk (B \ S) + P.rk S = P.rk (B ∪ S) := by
      have hu : B \ S ∪ S = B ∪ S := by ext e; simp only [mem_union, mem_sdiff]; tauto
      rw [P.contract_rk_add_rk, hu]
    have hIS_B : I \ (B \ S) = I \ B := by
      ext e; simp only [mem_sdiff]
      exact ⟨fun ⟨heI, hn⟩ ↦ ⟨heI, fun heB ↦ hn ⟨heB, fun heS ↦ hdisjIS.le_bot ⟨heI, heS⟩⟩⟩,
        fun ⟨heI, hnB⟩ ↦ ⟨heI, fun h ↦ hnB h.1⟩⟩
    have hS_le : P.rk S ≤ P.rk (B ∩ S) + (S \ B).ncard := by
      have h := P.inducedMatroid_rk_le hS (inter_subset_right.trans hS : B ∩ S ⊆ P.E)
      have hs : S \ (B ∩ S) = S \ B := by ext e; simp only [mem_sdiff, mem_inter_iff]; tauto
      rwa [hrk, hs] at h
    have hsub := P.rk_submod B S
    have hsplit : ((I ∪ S) \ B).ncard = (I \ B).ncard + (S \ B).ncard := by
      rw [union_sdiff_distrib]
      exact ncard_union_eq (hdisjIS.mono sdiff_subset sdiff_subset)
        hIfin.sdiff (P.finite_ground.subset hS).sdiff
    rw [hIS_B] at h1; omega
  omega

/-- A polymatroid isomorphism `e : P.Iso Q` induces a matroid isomorphism between the ground-set
induced matroids `P.inducedMatroid` and `Q.inducedMatroid`. -/
noncomputable def Iso.inducedMatroid (e : P.Iso Q) :
    P.inducedMatroid.Iso Q.inducedMatroid := by
  let f : P.inducedMatroid.E ≃ Q.inducedMatroid.E :=
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨(e.toEquiv ⟨x, inducedMatroid_ground P ▸ hx⟩).val,
          (inducedMatroid_ground Q).symm ▸ (e.toEquiv ⟨x, inducedMatroid_ground P ▸ hx⟩).property⟩
      invFun := fun ⟨y, hy⟩ ↦
        ⟨(e.toEquiv.symm ⟨y, inducedMatroid_ground Q ▸ hy⟩).val,
          (inducedMatroid_ground P).symm ▸
            (e.toEquiv.symm ⟨y, inducedMatroid_ground Q ▸ hy⟩).property⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext; simp
      right_inv := fun ⟨_, _⟩ ↦ by ext; simp }
  refine Matroid.Iso.ofForallIndep f fun I ↦ ?_
  let I₀ : Set α := (↑) '' I
  have hI₀ : I₀ ⊆ P.E := by rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact inducedMatroid_ground P ▸ hx
  have hfI : ((↑) '' (f '' I) : Set β) = e.image I₀ := by
    ext y; rw [Iso.image_def]; constructor
    · rintro ⟨_, ⟨⟨x, hx⟩, hxI, rfl⟩, rfl⟩
      exact ⟨e.toEquiv ⟨x, inducedMatroid_ground P ▸ hx⟩,
        ⟨⟨x, inducedMatroid_ground P ▸ hx⟩, ⟨⟨x, hx⟩, hxI, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨x, hxPE⟩, ⟨⟨a, ha⟩, haI, hax⟩, rfl⟩, rfl⟩
      cases hax
      exact ⟨f ⟨x, ha⟩, ⟨⟨x, ha⟩, haI, rfl⟩, rfl⟩
  rw [hfI, inducedMatroid_indep_iff, inducedMatroid_indep_iff,
    and_iff_right hI₀, and_iff_right (e.image_subset_ground I₀)]
  refine ⟨fun h K hK ↦ ?_, fun h J hJ ↦ ?_⟩
  · have hKE : K ⊆ Q.E := hK.trans (e.image_subset_ground I₀)
    have hsymm : e.symm.image K ⊆ I₀ := by
      simpa only [e.symm_image_image hI₀] using e.symm.image_mono hK
    rw [← e.image_symm_image hKE, e.defect_image]
    exact h (e.symm.image K) hsymm
  · rw [← e.defect_image J]; exact h (e.image J) (e.image_mono hJ)

/-- Isomorphic polymatroids have isomorphic ground-set induced matroids. -/
lemma IsIso.inducedMatroid (h : P.IsIso Q) : P.inducedMatroid.IsIso Q.inducedMatroid :=
  h.map Iso.inducedMatroid

/-- For any finite matroid `M`, the ground-set induced matroid of `ofMatroid M` recovers `M`. -/
@[simp] theorem ofMatroid_inducedMatroid (M : Matroid α) [M.Finite] :
    (ofMatroid M).inducedMatroid = M := by
  refine Matroid.ext_indep rfl fun I hI ↦ ?_
  rw [inducedMatroid_ground, ofMatroid_ground] at hI
  rw [inducedMatroid_indep_iff_ncard_le_rk, ofMatroid_ground, and_iff_right hI]
  refine ⟨fun hall ↦ ?_, fun hInd J hJI ↦ ?_⟩
  · have hle := hall I Subset.rfl
    rw [ofMatroid_rk] at hle
    rw [← M.nullity_eq_zero_iff_indep hI (M.set_finite I hI), Matroid.nullity_def,
      inter_eq_self_of_subset_left hI]; omega
  · rw [ofMatroid_rk, (hInd.subset hJI).rk_eq_ncard]

end InducedMatroid

end

end Polymatroid

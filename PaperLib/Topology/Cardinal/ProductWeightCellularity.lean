module

public import PaperLib.Topology.Cardinal.Defs
public import PaperLib.Topology.Metrizable.DenseMetrizable
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Cardinal Invariants of Products and One-Point Compactifications

This module develops global topological cardinal invariants—the $\pi$-weight $\pi w(X)$
(`TopologicalSpace.piWeight`), topological weight $w(X)$ (`TopologicalSpace.topologicalWeight`),
topological density $d(X)$ (`TopologicalSpace.topologicalDensity`), cellularity $c(X)$
(`TopologicalSpace.cellularity`), and the strict cellularity bound $\hat{c}(X)$
(`TopologicalSpace.cellularityHat`)—on arbitrary real powers $S \to \mathbb{R}$, countable powers
$\mathbb{N} \to X$, finite powers $\mathrm{Fin}\,n \to X$, and Alexandroff one-point
compactifications `OnePoint α`, together with canonical product homeomorphisms, diagonal
embeddings, and infinite tail projections.

## Main declarations

- `TopologicalSpace.listNatPiCylinder`, `TopologicalSpace.finNatPiCylinder`,
  `TopologicalSpace.listRealCylinder`: finite-list and prefix cylinder subsets in $\mathbb{N} \to X$
  and $S \to \mathbb{R}$.
- `TopologicalSpace.topologicalWeight_le_of_isEmbedding`,
  `TopologicalSpace.topologicalWeight_pi_real_le_max_aleph0`: embedding monotonicity of topological
  weight and the product bound $w(S \to \mathbb{R}) \le \max(\aleph_0, \#S)$.
- `TopologicalSpace.aleph0_le_topologicalDensity`, `TopologicalSpace.aleph0_le_piWeight`,
  `TopologicalSpace.piWeight_le_aleph0_of_secondCountableTopology`,
  `TopologicalSpace.hasSigmaDisjointPiBase_of_piWeight_le_aleph0`: infinite $T_1$ lower bounds and
  countable $\pi$-weight criteria for $\sigma$-disjoint $\pi$-bases.
- `TopologicalSpace.piWeight_le_of_continuous_isOpenMap_surjective`,
  `TopologicalSpace.piWeight_le_piWeight_fun_nat`,
  `TopologicalSpace.piWeight_fun_nat_le_max_aleph0`,
  `TopologicalSpace.piWeight_fun_nat_eq_of_aleph0_le`, `TopologicalSpace.piWeight_fun_nat_eq`,
  `TopologicalSpace.piWeight_fun_nat_eq_of_subsingleton`: behavior of $\pi$-weight under continuous
  open surjections and on countable powers $\mathbb{N} \to X$.
- `TopologicalSpace.card_lt_cellularityHat_of_isCellularFamily`,
  `TopologicalSpace.cellularityHat_le_cellularityHat_fun_nat`,
  `TopologicalSpace.cellularityHat_prod_le_cellularityHat_fun_nat`,
  `TopologicalSpace.mk_lt_cellularityHat_onePoint`,
  `TopologicalSpace.piWeight_onePoint_of_infinite`: structural bounds on $\hat{c}(X)$ and exact
  cardinal invariants of `OnePoint α` for discrete spaces $\alpha$.
- `TopologicalSpace.exists_member_card_gt_of_hasSigmaDisjointPiBase_of_lt_piWeight`,
  `TopologicalSpace.exists_member_card_ge_of_hasSigmaDisjointPiBase_of_lt_piWeight`,
  `TopologicalSpace.exists_member_card_ge_of_hasSigmaDisjointPiBase_of_lt_cof`,
  `TopologicalSpace.separableSpace_of_hasSigmaDisjointPiBase_of_cellularity_le_aleph0`,
  `TopologicalSpace.HasSuslinProperty.separableSpace_of_hasSigmaDisjointPiBase`: cofinality bounds
  for countable unions forming a $\pi$-base of $\mathbb{N} \to X$, and separability of Suslin spaces
  admitting a $\sigma$-disjoint $\pi$-base.
- `TopologicalSpace.natConsHomeomorph`, `TopologicalSpace.natPairEmb`,
  `TopologicalSpace.infiniteTailCompl`, `TopologicalSpace.infiniteTailSeq`,
  `TopologicalSpace.infiniteTailProj`, `TopologicalSpace.isEmbedding_const_pi`: head-tail splitting
  homeomorphism, diagonal embeddings, and continuous open surjective tail projections on infinite
  products.
-/

@[expose] public section

namespace TopologicalSpace

section CylinderSets

open Set

/-- For a family $\mathcal{B}$ of subsets of $X$ and a finite list $l$ of pairs in
$\mathbb{N} \times \mathcal{B}$, the *countable-power list cylinder* in $\mathbb{N} \to X$ consists
of all sequences $g$ satisfying $g(n) \in U$ for every $(n, U) \in l$. -/
def listNatPiCylinder {X : Type*} {B : Set (Set X)} (l : List (ℕ × ↥B)) : Set (ℕ → X) :=
  {g : ℕ → X | ∀ p ∈ l, g p.1 ∈ p.2.val}

/-- Definitional unfolding of `TopologicalSpace.listNatPiCylinder`. -/
lemma listNatPiCylinder_def {X : Type*} {B : Set (Set X)} (l : List (ℕ × ↥B)) :
    listNatPiCylinder l = {g : ℕ → X | ∀ p ∈ l, g p.1 ∈ p.2.val} :=
  rfl

@[simp, grind =]
lemma mem_listNatPiCylinder_iff {X : Type*} {B : Set (Set X)} {l : List (ℕ × ↥B)} {g : ℕ → X} :
    g ∈ listNatPiCylinder l ↔ ∀ p ∈ l, g p.1 ∈ p.2.val :=
  Iff.rfl

@[simp, grind =]
lemma listNatPiCylinder_nil {X : Type*} {B : Set (Set X)} :
    listNatPiCylinder ([] : List (ℕ × ↥B)) = Set.univ := by ext g; simp

@[simp, grind =]
lemma listNatPiCylinder_cons {X : Type*} {B : Set (Set X)} (p : ℕ × ↥B) (l : List (ℕ × ↥B)) :
    listNatPiCylinder (p :: l) = ((fun g : ℕ → X ↦ g p.1) ⁻¹' p.2.val) ∩ listNatPiCylinder l := by
  ext g; simp [List.mem_cons, forall_eq_or_imp]

/-- For a family $\mathcal{B}$ of subsets of $X$ and a dependent pair $(n, b)$ with
$b : \mathrm{Fin}\,n \to \mathcal{B}$, the *prefix cylinder* in $\mathbb{N} \to X$ consists of all
sequences $g$ satisfying $g(i) \in b(i)$ for every $i : \mathrm{Fin}\,n$. -/
def finNatPiCylinder {X : Type*} {B : Set (Set X)} (p : Σ n : ℕ, Fin n → ↥B) : Set (ℕ → X) :=
  {g : ℕ → X | ∀ i : Fin p.1, g i.val ∈ (p.2 i).val}

/-- Definitional unfolding of `TopologicalSpace.finNatPiCylinder`. -/
lemma finNatPiCylinder_def {X : Type*} {B : Set (Set X)} (p : Σ n : ℕ, Fin n → ↥B) :
    finNatPiCylinder p = {g : ℕ → X | ∀ i : Fin p.1, g i.val ∈ (p.2 i).val} :=
  rfl

@[simp, grind =]
lemma mem_finNatPiCylinder_iff {X : Type*} {B : Set (Set X)} {p : Σ n : ℕ, Fin n → ↥B}
    {g : ℕ → X} : g ∈ finNatPiCylinder p ↔ ∀ i : Fin p.1, g i.val ∈ (p.2 i).val :=
  Iff.rfl

/-- Every prefix cylinder `finNatPiCylinder ⟨n, b⟩` belongs to the range of `listNatPiCylinder`. -/
lemma range_finNatPiCylinder_subset_range_listNatPiCylinder {X : Type*} {B : Set (Set X)} :
    range (finNatPiCylinder (B := B)) ⊆ range (listNatPiCylinder (B := B)) := by
  rintro _ ⟨⟨n, b⟩, rfl⟩
  let l : List (ℕ × ↥B) := (List.finRange n).map fun i ↦ (i.val, b i)
  refine ⟨l, ?_⟩
  ext g
  simp only [l, mem_listNatPiCylinder_iff, mem_finNatPiCylinder_iff, List.mem_map,
    List.mem_finRange, true_and]
  exact ⟨fun hg i ↦ hg (i.val, b i) ⟨i, rfl⟩, by rintro hg _ ⟨i, rfl⟩; exact hg i⟩

/-- For an index type $S$, a family $\mathcal{B}_0$ of subsets of $\mathbb{R}$, and a finite list
$l$ of pairs in $S \times \mathcal{B}_0$, the *real-power list cylinder* in $S \to \mathbb{R}$
consists of all functions $z$ satisfying $z(s) \in U$ for every $(s, U) \in l$. -/
def listRealCylinder {S : Type*} {B₀ : Set (Set ℝ)} (l : List (S × ↥B₀)) : Set (S → ℝ) :=
  {z : S → ℝ | ∀ p ∈ l, z p.1 ∈ p.2.val}

/-- Definitional unfolding of `TopologicalSpace.listRealCylinder`. -/
lemma listRealCylinder_def {S : Type*} {B₀ : Set (Set ℝ)} (l : List (S × ↥B₀)) :
    listRealCylinder l = {z : S → ℝ | ∀ p ∈ l, z p.1 ∈ p.2.val} :=
  rfl

@[simp, grind =]
lemma mem_listRealCylinder_iff {S : Type*} {B₀ : Set (Set ℝ)} {l : List (S × ↥B₀)} {z : S → ℝ} :
    z ∈ listRealCylinder l ↔ ∀ p ∈ l, z p.1 ∈ p.2.val :=
  Iff.rfl

@[simp, grind =]
lemma listRealCylinder_nil {S : Type*} {B₀ : Set (Set ℝ)} :
    listRealCylinder ([] : List (S × ↥B₀)) = Set.univ := by ext z; simp

@[simp, grind =]
lemma listRealCylinder_cons {S : Type*} {B₀ : Set (Set ℝ)} (p : S × ↥B₀) (l : List (S × ↥B₀)) :
    listRealCylinder (p :: l) = ((fun z : S → ℝ ↦ z p.1) ⁻¹' p.2.val) ∩ listRealCylinder l := by
  ext z; simp [List.mem_cons, forall_eq_or_imp]

/-- Non-vacuity witness for `TopologicalSpace.listRealCylinder` on $\mathbb{N} \to \mathbb{R}$: the
constant zero sequence lies in the basic cylinder requiring coordinate $0$ in $(-1, 1)$. -/
theorem mem_listRealCylinder_const_zero_Ioo :
    (fun _ : ℕ ↦ (0 : ℝ)) ∈
      listRealCylinder (B₀ := {Set.Ioo (-1 : ℝ) 1}) [(0, ⟨Set.Ioo (-1) 1, rfl⟩)] := by
  simp

/-- Non-tautology witness for `TopologicalSpace.listRealCylinder` on $\mathbb{N} \to \mathbb{R}$:
the constant sequence $2$ lies outside the basic cylinder requiring coordinate $0$ in $(-1, 1)$. -/
theorem not_mem_listRealCylinder_const_two_Ioo :
    (fun _ : ℕ ↦ (2 : ℝ)) ∉
      listRealCylinder (B₀ := {Set.Ioo (-1 : ℝ) 1}) [(0, ⟨Set.Ioo (-1) 1, rfl⟩)] := by
  simp

end CylinderSets

section WeightAndCountablePowerPiWeight

open Topology Set Cardinal

/-- Every cylinder set `listRealCylinder l` formed from a topological basis $\mathcal{B}_0$ of
$\mathbb{R}$ is open in the product space $S \to \mathbb{R}$. -/
lemma isOpen_listRealCylinder {S : Type*} {B₀ : Set (Set ℝ)} (hB₀ : IsTopologicalBasis B₀) :
    ∀ l : List (S × ↥B₀), IsOpen (listRealCylinder l)
  | [] => by
    rw [listRealCylinder_nil]
    exact isOpen_univ
  | p :: l => by
    rw [listRealCylinder_cons]
    exact ((hB₀.isOpen p.2.property).preimage (continuous_apply p.1)).inter
      (isOpen_listRealCylinder hB₀ l)

/-- If $\mathcal{B}_0$ is a topological basis of $\mathbb{R}$, then the family of all finite-list
cylinders `listRealCylinder l` forms a topological basis of the product space $S \to \mathbb{R}$. -/
lemma isTopologicalBasis_range_listRealCylinder (S : Type*) {B₀ : Set (Set ℝ)}
    (hB₀ : IsTopologicalBasis B₀) :
    IsTopologicalBasis (range (listRealCylinder (S := S) (B₀ := B₀))) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨l, rfl⟩
    exact isOpen_listRealCylinder hB₀ l
  · intro z₀ W hz₀W hWopen
    obtain ⟨I, U, hU, hsub⟩ := isOpen_pi_iff.mp hWopen z₀ hz₀W
    choose b hbB hzb hbsub using fun s : I ↦
      hB₀.exists_subset_of_mem_open (hU s.val s.property).2 (hU s.val s.property).1
    let l : List (S × ↥B₀) := I.attach.toList.map fun s ↦ (s.val, ⟨b s, hbB s⟩)
    refine ⟨listRealCylinder l, mem_range_self l, ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨s, -, rfl⟩
      exact hzb s
    · intro z hz
      refine hsub fun s hsI ↦ ?_
      let sSub : I := ⟨s, Finset.mem_coe.mp hsI⟩
      have hmem_l : (s, (⟨b sSub, hbB sSub⟩ : ↥B₀)) ∈ l :=
        List.mem_map.mpr ⟨sSub, Finset.mem_toList.mpr (Finset.mem_attach I sSub), rfl⟩
      exact hbsub sSub (hz _ hmem_l)

universe u

/-- For any index type $S$, the topological weight of the product space $S \to \mathbb{R}$ satisfies
$w(S \to \mathbb{R}) \le \max(\aleph_0, \#S)$. -/
theorem topologicalWeight_pi_real_le_max_aleph0 (S : Type u) :
    topologicalWeight (S → ℝ) ≤ max Cardinal.aleph0 #S := by
  obtain ⟨B₀, hB₀cnt, -, hB₀basis⟩ := exists_countable_basis ℝ
  have : Countable ↥B₀ := hB₀cnt.to_subtype
  have hB₀card : Cardinal.lift.{u} #↥B₀ ≤ Cardinal.aleph0 :=
    Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0
  have hbasis : IsTopologicalBasis (range (listRealCylinder (S := S) (B₀ := B₀))) :=
    isTopologicalBasis_range_listRealCylinder S hB₀basis
  have hle₁ : topologicalWeight (S → ℝ) ≤ #(List (S × ↥B₀)) :=
    (topologicalWeight_le_card_of_isTopologicalBasis hbasis).trans mk_range_le
  have hle₂ : #(List (S × ↥B₀)) ≤ max Cardinal.aleph0 #(S × ↥B₀) :=
    Cardinal.mk_list_le_max (S × ↥B₀)
  have hprod : #(S × ↥B₀) ≤ max Cardinal.aleph0 #S := by
    rw [Cardinal.mk_prod, Cardinal.lift_uzero]
    calc
      #S * Cardinal.lift.{u} #↥B₀ ≤ max Cardinal.aleph0 #S * Cardinal.aleph0 :=
        mul_le_mul' (le_max_right Cardinal.aleph0 #S) hB₀card
      _ = max Cardinal.aleph0 #S :=
        Cardinal.mul_eq_left (le_max_left Cardinal.aleph0 #S) (le_max_left Cardinal.aleph0 #S)
          aleph0_pos.ne'
  exact hle₁.trans (hle₂.trans (max_le (le_max_left Cardinal.aleph0 #S) hprod))

section Invariants

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Monotonicity of `TopologicalSpace.topologicalWeight` under topological embeddings: if
$f : X \to Y$ is a topological embedding between spaces in the same universe, then
$w(X) \le w(Y)$. -/
theorem topologicalWeight_le_of_isEmbedding {f : X → Y} (hf : IsEmbedding f) :
    topologicalWeight X ≤ topologicalWeight Y := by
  rw [topologicalWeight_def Y]
  refine le_csInf (nonempty_topologicalWeight_set Y) ?_
  rintro κ ⟨B, hB, rfl⟩
  have hB' : IsTopologicalBasis ((preimage f) '' B) := by
    rw [hf.eq_induced]
    exact hB.induced f
  exact (topologicalWeight_le_card_of_isTopologicalBasis hB').trans mk_image_le

/-- In any infinite $T_1$ space $X$, every dense subset $D \subseteq X$ satisfies
$\aleph_0 \le \#D$. -/
lemma aleph0_le_mk_of_dense [T1Space X] [Infinite X] {D : Set X} (hD : Dense D) :
    Cardinal.aleph0 ≤ #D := by
  by_contra! hlt
  have hfin : D.Finite := mk_set_lt_aleph0_iff.mp hlt
  have huniv : D = Set.univ := by
    rw [← hfin.isClosed.closure_eq, hD.closure_eq]
  have : Finite X := finite_univ_iff.mp (huniv ▸ hfin)
  exact not_finite X

/-- In any infinite $T_1$ topological space $X$, $\aleph_0 \le d(X)$. -/
theorem aleph0_le_topologicalDensity [T1Space X] [Infinite X] :
    Cardinal.aleph0 ≤ topologicalDensity X := by
  obtain ⟨D, hDdense, hDcard⟩ := exists_dense_card_eq_topologicalDensity X
  rw [← hDcard]
  exact aleph0_le_mk_of_dense hDdense

/-- In any infinite $T_1$ topological space $X$, $\aleph_0 \le \pi w(X)$. -/
theorem aleph0_le_piWeight [T1Space X] [Infinite X] :
    Cardinal.aleph0 ≤ piWeight X :=
  aleph0_le_topologicalDensity.trans (topologicalDensity_le_piWeight X)

/-- Every second-countable topological space $X$ satisfies $\pi w(X) \le \aleph_0$. -/
lemma piWeight_le_aleph0_of_secondCountableTopology [SecondCountableTopology X] :
    piWeight X ≤ Cardinal.aleph0 := by
  obtain ⟨B, hBcnt, -, hBbasis⟩ := exists_countable_basis X
  have : Countable ↥B := hBcnt.to_subtype
  exact (piWeight_le_topologicalWeight X).trans
    ((topologicalWeight_le_card_of_isTopologicalBasis hBbasis).trans Cardinal.mk_le_aleph0)

/-- Every topological space $X$ with $\pi w(X) \le \aleph_0$ admits a $\sigma$-disjoint
$\pi$-base. -/
theorem hasSigmaDisjointPiBase_of_piWeight_le_aleph0 (h : piWeight X ≤ Cardinal.aleph0) :
    HasSigmaDisjointPiBase X := by
  obtain ⟨P, hPpi, hPcard⟩ := exists_isPiBase_card_eq_piWeight X
  have hPcnt : P.Countable := Cardinal.le_aleph0_iff_set_countable.mp (hPcard.trans_le h)
  exact hasSigmaDisjointPiBase_iff.mpr
    ⟨P, isSigmaDisjointPiBase_iff.mpr ⟨hPpi, hPcnt.isSigmaDisjointFamily⟩⟩

/-- Direct image under any continuous open surjection $f : Y \to X$ maps a $\pi$-base of $Y$ to a
$\pi$-base of $X$. -/
lemma isPiBase_image_of_continuous_isOpenMap_surjective {f : Y → X} {P : Set (Set Y)}
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f)
    (hP : IsPiBase P) :
    IsPiBase ((Set.image f) '' P) := by
  refine isPiBase_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨W, hWP, rfl⟩
    exact ⟨hf_open W (hP.isOpen hWP), (hP.nonempty hWP).image f⟩
  · rintro U hUopen ⟨x, hxU⟩
    rcases hf_surj x with ⟨y, rfl⟩
    obtain ⟨W, hWP, hWsub⟩ := hP.exists_subset (hUopen.preimage hf_cont) ⟨y, hxU⟩
    exact ⟨f '' W, mem_image_of_mem _ hWP, image_subset_iff.mpr hWsub⟩

/-- If $f : Y \to X$ is a continuous open surjection between spaces in the same universe, then
$\pi w(X) \le \pi w(Y)$. -/
theorem piWeight_le_of_continuous_isOpenMap_surjective {f : Y → X} (hf_cont : Continuous f)
    (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f) :
    piWeight X ≤ piWeight Y := by
  rw [piWeight_def Y]
  refine le_csInf (nonempty_piWeight_set Y) ?_
  rintro κ ⟨P, hP, rfl⟩
  exact (piWeight_le_card_of_isPiBase
    (isPiBase_image_of_continuous_isOpenMap_surjective hf_cont hf_open hf_surj hP)).trans
    mk_image_le

/-- In any subsingleton topological space $Z$, $\pi w(Z) \le 1$. -/
lemma piWeight_le_one_of_subsingleton (Z : Type u) [TopologicalSpace Z] [Subsingleton Z] :
    piWeight Z ≤ 1 := by
  rcases isEmpty_or_nonempty Z with hEmpty | hne
  · rw [piWeight_of_isEmpty Z]
    exact zero_le_one
  · have hpi : IsPiBase ({(Set.univ : Set Z)} : Set (Set Z)) := by
      refine isPiBase_iff.mpr ⟨?_, ?_⟩
      · intro U hU
        rw [mem_singleton_iff.mp hU]
        exact ⟨isOpen_univ, Set.univ_nonempty⟩
      · intro V _ ⟨z, hz⟩
        refine ⟨Set.univ, mem_singleton _, fun y _ ↦ ?_⟩
        rwa [Subsingleton.elim y z]
    exact (piWeight_le_card_of_isPiBase hpi).trans (by simp)

/-- For any topological space $X$, $\pi w(X) \le \pi w(\mathbb{N} \to X)$. -/
theorem piWeight_le_piWeight_fun_nat : piWeight X ≤ piWeight (ℕ → X) := by
  rcases isEmpty_or_nonempty X with hEmpty | ⟨x₀⟩
  · have : IsEmpty (ℕ → X) := ⟨fun g ↦ isEmptyElim (g 0)⟩
    rw [piWeight_of_isEmpty X, piWeight_of_isEmpty (ℕ → X)]
  · exact piWeight_le_of_continuous_isOpenMap_surjective (f := fun g : ℕ → X ↦ g 0)
      (continuous_apply 0) (isOpenMap_eval 0) (fun x ↦ ⟨fun _ ↦ x, rfl⟩)

/-- If $X$ is nonempty and $\mathcal{B}$ is a $\pi$-base for $X$, then the family of prefix
cylinders `range (finNatPiCylinder (B := B))` is a $\pi$-base for $\mathbb{N} \to X$. -/
lemma isPiBase_range_finNatPiCylinder [Nonempty X] {B : Set (Set X)} (hB : IsPiBase B) :
    IsPiBase (range (finNatPiCylinder (B := B))) := by
  rcases ‹Nonempty X› with ⟨x₀⟩
  refine isPiBase_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨⟨n, b⟩, rfl⟩
    have hopen : IsOpen (finNatPiCylinder ⟨n, b⟩) := by
      have heq : finNatPiCylinder ⟨n, b⟩ =
          ⋂ i : Fin n, (fun g : ℕ → X ↦ g i.val) ⁻¹' (b i).val := by
        ext g
        simp [finNatPiCylinder_def]
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦ (hB.isOpen (b i).property).preimage
          (continuous_apply i.val)
    choose x hx using fun i : Fin n ↦ hB.nonempty (b i).property
    refine ⟨hopen, ⟨fun m ↦ if h : m < n then x ⟨m, h⟩ else x₀, fun i ↦ ?_⟩⟩
    simp [i.isLt, hx i]
  · rintro W hWopen ⟨g₀, hg₀W⟩
    obtain ⟨I, U, hU, hsub⟩ := isOpen_pi_iff.mp hWopen g₀ hg₀W
    let n : ℕ := I.sup id + 1
    have hVopen : ∀ i : Fin n, IsOpen (if i.val ∈ I then U i.val else Set.univ) := fun i ↦ by
      split_ifs with hi
      · exact (hU i.val hi).1
      · exact isOpen_univ
    have hVne : ∀ i : Fin n, (if i.val ∈ I then U i.val else Set.univ).Nonempty := fun i ↦ by
      split_ifs with hi
      · exact ⟨g₀ i.val, (hU i.val hi).2⟩
      · exact ⟨g₀ i.val, trivial⟩
    choose b hbB hbsub using fun i : Fin n ↦ hB.exists_subset (hVopen i) (hVne i)
    let p : Σ k : ℕ, Fin k → ↥B := ⟨n, fun i ↦ ⟨b i, hbB i⟩⟩
    refine ⟨finNatPiCylinder p, mem_range_self p, fun g hg ↦ hsub fun m hmI ↦ ?_⟩
    have hmI' : m ∈ I := Finset.mem_coe.mp hmI
    have hmn : m < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hmI')
    simpa [hmI'] using hbsub ⟨m, hmn⟩ (hg ⟨m, hmn⟩)

/-- For any topological space $X$, $\pi w(\mathbb{N} \to X) \le \max(\aleph_0, \pi w(X))$. -/
theorem piWeight_fun_nat_le_max_aleph0 :
    piWeight (ℕ → X) ≤ max Cardinal.aleph0 (piWeight X) := by
  rcases isEmpty_or_nonempty X with hEmpty | hne
  · have : IsEmpty (ℕ → X) := ⟨fun g ↦ isEmptyElim (g 0)⟩
    rw [piWeight_of_isEmpty (ℕ → X)]
    exact OrderBot.bot_le _
  · obtain ⟨B, hBpi, hBcard⟩ := exists_isPiBase_card_eq_piWeight X
    rw [← hBcard]
    have hpi : IsPiBase (range (finNatPiCylinder (B := B))) := isPiBase_range_finNatPiCylinder hBpi
    have hle₁ : piWeight (ℕ → X) ≤ #(range (finNatPiCylinder (B := B))) :=
      piWeight_le_card_of_isPiBase hpi
    have hle₂ : #(range (finNatPiCylinder (B := B))) ≤ #(List (ℕ × ↥B)) :=
      (mk_le_mk_of_subset range_finNatPiCylinder_subset_range_listNatPiCylinder).trans mk_range_le
    have hle₃ : #(List (ℕ × ↥B)) ≤ max Cardinal.aleph0 #(ℕ × ↥B) :=
      Cardinal.mk_list_le_max (ℕ × ↥B)
    have hprod : #(ℕ × ↥B) ≤ max Cardinal.aleph0 #↥B := by
      rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
      calc
        Cardinal.aleph0 * #↥B ≤ Cardinal.aleph0 * max Cardinal.aleph0 #↥B :=
          mul_le_mul' le_rfl (le_max_right Cardinal.aleph0 #↥B)
        _ = max Cardinal.aleph0 #↥B :=
          Cardinal.mul_eq_right (le_max_left Cardinal.aleph0 #↥B)
            (le_max_left Cardinal.aleph0 #↥B) aleph0_pos.ne'
    exact hle₁.trans (hle₂.trans (hle₃.trans (max_le (le_max_left Cardinal.aleph0 #↥B) hprod)))

/-- If $\aleph_0 \le \pi w(X)$, then $\pi w(\mathbb{N} \to X) = \pi w(X)$. -/
theorem piWeight_fun_nat_eq_of_aleph0_le (h : Cardinal.aleph0 ≤ piWeight X) :
    piWeight (ℕ → X) = piWeight X :=
  le_antisymm (piWeight_fun_nat_le_max_aleph0.trans (max_le h le_rfl)) piWeight_le_piWeight_fun_nat

/-- For any infinite $T_1$ topological space $X$, $\pi w(\mathbb{N} \to X) = \pi w(X)$. -/
theorem piWeight_fun_nat_eq [T1Space X] [Infinite X] :
    piWeight (ℕ → X) = piWeight X :=
  piWeight_fun_nat_eq_of_aleph0_le aleph0_le_piWeight

/-- For any subsingleton topological space $X$, $\pi w(\mathbb{N} \to X) = \pi w(X)$. -/
theorem piWeight_fun_nat_eq_of_subsingleton [Subsingleton X] :
    piWeight (ℕ → X) = piWeight X := by
  let e : (ℕ → X) ≃ₜ X :=
    { toFun := fun g ↦ g 0
      invFun := fun x _ ↦ x
      left_inv := fun g ↦ funext fun n ↦ Subsingleton.elim (g 0) (g n)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_apply 0
      continuous_invFun := continuous_pi fun _ ↦ continuous_id }
  exact e.piWeight_eq

end Invariants

end WeightAndCountablePowerPiWeight

section CellularityHatOnePointAndCofinality

open Topology Set Cardinal

universe u

variable {X : Type u} [TopologicalSpace X]

/-- In any topological space $Z$, every cellular family $\mathcal{C}$ satisfies
$\#\mathcal{C} < \hat{c}(Z)$. -/
lemma card_lt_cellularityHat_of_isCellularFamily {Z : Type u} [TopologicalSpace Z]
    {C : Set (Set Z)} (hC : IsCellularFamily C) : #↥C < cellularityHat Z := by
  by_contra! hle
  exact not_exists_isCellularFamily_card_eq_of_cellularityHat_le hle ⟨C, hC, rfl⟩

/-- For any topological space $Z$, $0 < \hat{c}(Z)$. -/
lemma cellularityHat_pos (Z : Type u) [TopologicalSpace Z] : 0 < cellularityHat Z := by
  simpa using card_lt_cellularityHat_of_isCellularFamily (isCellularFamily_empty (X := Z))

/-- For any nonempty topological space $Z$, $1 < \hat{c}(Z)$. -/
lemma one_lt_cellularityHat_of_nonempty (Z : Type u) [TopologicalSpace Z] [Nonempty Z] :
    1 < cellularityHat Z := by
  have hcell : IsCellularFamily ({(Set.univ : Set Z)} : Set (Set Z)) := by
    refine isCellularFamily_iff.mpr ⟨?_, Set.pairwise_singleton Set.univ Disjoint⟩
    intro U hU
    rw [mem_singleton_iff.mp hU]
    exact ⟨isOpen_univ, Set.univ_nonempty⟩
  simpa using card_lt_cellularityHat_of_isCellularFamily hcell

/-- Any two empty topological spaces in the same universe have equal `cellularityHat`. -/
lemma cellularityHat_eq_of_isEmpty {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    [IsEmpty Y] [IsEmpty Z] : cellularityHat Y = cellularityHat Z :=
  (cellularityHat_of_isEmpty Y).trans (cellularityHat_of_isEmpty Z).symm

/-- For any topological space $Y$, $\hat{c}(Y) \le \hat{c}(\mathbb{N} \to Y)$. -/
theorem cellularityHat_le_cellularityHat_fun_nat (Y : Type u) [TopologicalSpace Y] :
    cellularityHat Y ≤ cellularityHat (ℕ → Y) := by
  rcases isEmpty_or_nonempty Y with hEmpty | ⟨y₀⟩
  · have : IsEmpty (ℕ → Y) := ⟨fun g ↦ isEmptyElim (g 0)⟩
    exact (cellularityHat_eq_of_isEmpty (Y := Y) (Z := ℕ → Y)).le
  · exact cellularityHat_le_of_continuous_surjective (f := fun g : ℕ → Y ↦ g 0)
      (continuous_apply 0) fun y ↦ ⟨fun _ ↦ y, rfl⟩

/-- For any topological space $X$, $\hat{c}(X \times X) \le \hat{c}(\mathbb{N} \to X)$. -/
theorem cellularityHat_prod_le_cellularityHat_fun_nat :
    cellularityHat (X × X) ≤ cellularityHat (ℕ → X) := by
  rcases isEmpty_or_nonempty X with hEmpty | ⟨x₀⟩
  · have : IsEmpty (ℕ → X) := ⟨fun g ↦ isEmptyElim (g 0)⟩
    exact (cellularityHat_eq_of_isEmpty (Y := X × X) (Z := ℕ → X)).le
  · exact cellularityHat_le_of_continuous_surjective (f := fun g : ℕ → X ↦ (g 0, g 1))
      ((continuous_apply 0).prodMk (continuous_apply 1)) fun ⟨x₁, x₂⟩ ↦
        ⟨fun n ↦ if n = 0 then x₁ else x₂, by simp⟩

private lemma isOpen_singleton_coe_onePoint {α : Type u} [TopologicalSpace α] [DiscreteTopology α]
    (a : α) : IsOpen ({(a : OnePoint α)} : Set (OnePoint α)) := by
  rw [← image_singleton]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap {a} (isOpen_discrete _)

private lemma mk_range_singleton_coe_onePoint (α : Type u) :
    #(Set.range (fun a : α ↦ ({(a : OnePoint α)} : Set (OnePoint α)))) = #α :=
  Cardinal.mk_range_eq _ fun _ _ h ↦ OnePoint.coe_injective (singleton_eq_singleton_iff.mp h)

/-- For any infinite discrete space $\alpha$, the isolated singletons
$\{\{(a : \mathrm{OnePoint}\,\alpha)\} \mid a \in \alpha\}$ form a $\pi$-base of `OnePoint α`. -/
lemma isPiBase_singletons_onePoint {α : Type u} [TopologicalSpace α] [DiscreteTopology α]
    [Infinite α] :
    IsPiBase (Set.range (fun a : α ↦ ({(a : OnePoint α)} : Set (OnePoint α)))) := by
  refine isPiBase_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨isOpen_singleton_coe_onePoint a, ⟨(a : OnePoint α), rfl⟩⟩
  · rintro W hWopen ⟨x, hx⟩
    have ha : ∃ a : α, (a : OnePoint α) ∈ W := by
      induction x using OnePoint.rec with
      | infty =>
        have hfin : (OnePoint.some ⁻¹' W)ᶜ.Finite :=
          ((OnePoint.isOpen_iff_of_mem' hx).mp hWopen).1.finite DiscreteTopology.isDiscrete
        rcases hfin.infinite_compl.nonempty with ⟨a, ha⟩
        exact ⟨a, not_not.mp ha⟩
      | coe a => exact ⟨a, hx⟩
    rcases ha with ⟨a, ha⟩
    exact ⟨{(a : OnePoint α)}, mem_range_self a, singleton_subset_iff.mpr ha⟩

/-- For any discrete space $\alpha$, the isolated singletons
$\{\{(a : \mathrm{OnePoint}\,\alpha)\} \mid a \in \alpha\}$ form a cellular family in
`OnePoint α`. -/
lemma isCellularFamily_singletons_onePoint {α : Type u} [TopologicalSpace α] [DiscreteTopology α] :
    IsCellularFamily (Set.range (fun a : α ↦ ({(a : OnePoint α)} : Set (OnePoint α)))) := by
  refine isCellularFamily_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨isOpen_singleton_coe_onePoint a, ⟨(a : OnePoint α), rfl⟩⟩
  · rintro _ ⟨a₁, rfl⟩ _ ⟨a₂, rfl⟩ hne
    rw [disjoint_singleton]
    exact fun heq ↦ hne (congrArg (fun x : OnePoint α ↦ ({x} : Set (OnePoint α))) heq)

/-- For any discrete space $\alpha$, $\#\alpha < \hat{c}(\mathrm{OnePoint}\,\alpha)$. -/
theorem mk_lt_cellularityHat_onePoint {α : Type u} [TopologicalSpace α] [DiscreteTopology α] :
    #α < cellularityHat (OnePoint α) := by
  rw [← mk_range_singleton_coe_onePoint α]
  exact card_lt_cellularityHat_of_isCellularFamily isCellularFamily_singletons_onePoint

/-- For any infinite discrete space $\alpha$, $\pi w(\mathrm{OnePoint}\,\alpha) = \#\alpha$. -/
theorem piWeight_onePoint_of_infinite {α : Type u} [TopologicalSpace α] [DiscreteTopology α]
    [Infinite α] : piWeight (OnePoint α) = #α := by
  have hcard := mk_range_singleton_coe_onePoint α
  refine le_antisymm ((piWeight_le_card_of_isPiBase isPiBase_singletons_onePoint).trans hcard.le) ?_
  calc
    #α = _ := hcard.symm
    _ ≤ cellularity (OnePoint α) :=
      card_le_cellularity_of_isCellularFamily isCellularFamily_singletons_onePoint
    _ ≤ piWeight (OnePoint α) := cellularity_le_piWeight (OnePoint α)

/-- If $\bigcup_{n \in \mathbb{N}} \mathcal{F}_n$ is a $\pi$-base of $\mathbb{N} \to X$ and
$\aleph_0 < \pi w(X)$, then for every cardinal $\kappa < \pi w(X)$ there exists $k \in \mathbb{N}$
such that $\kappa < \#\mathcal{F}_k$. -/
lemma exists_member_card_gt_of_hasSigmaDisjointPiBase_of_lt_piWeight
    {F : ℕ → Set (Set (ℕ → X))} {κ : Cardinal.{u}} (hPi : IsPiBase (⋃ n : ℕ, F n))
    (hX_unc : Cardinal.aleph0 < piWeight X) (hκ : κ < piWeight X) :
    ∃ k : ℕ, κ < #↥(F k) := by
  by_contra! hle
  have hcov : (⋃ n : ℕ, F n) = ⋃ n : ULift.{u} ℕ, F n.down := by
    ext U
    simp [ULift.exists]
  have hle_sum : piWeight X ≤ Cardinal.aleph0 * max Cardinal.aleph0 κ := by
    calc
      piWeight X ≤ piWeight (ℕ → X) := piWeight_le_piWeight_fun_nat
      _ ≤ #(⋃ n : ℕ, F n) := piWeight_le_card_of_isPiBase hPi
      _ = #(⋃ n : ULift.{u} ℕ, F n.down) := by rw [hcov]
      _ ≤ Cardinal.sum (fun n : ULift.{u} ℕ ↦ #↥(F n.down)) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : ULift.{u} ℕ ↦ max Cardinal.aleph0 κ) :=
        Cardinal.sum_le_sum _ _ fun n ↦ (hle n.down).trans (le_max_right Cardinal.aleph0 κ)
      _ = #(ULift.{u} ℕ) * max Cardinal.aleph0 κ := Cardinal.sum_const' _ _
      _ = Cardinal.aleph0 * max Cardinal.aleph0 κ := by
        rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  have hmul : Cardinal.aleph0 * max Cardinal.aleph0 κ = max Cardinal.aleph0 κ :=
    Cardinal.mul_eq_right (le_max_left Cardinal.aleph0 κ) (le_max_left Cardinal.aleph0 κ)
      aleph0_pos.ne'
  exact not_lt_of_ge (hle_sum.trans_eq hmul) (max_lt hX_unc hκ)

/-- If $\bigcup_{n \in \mathbb{N}} \mathcal{F}_n$ is a $\pi$-base of $\mathbb{N} \to X$ and
$\aleph_0 < \pi w(X)$, then for every cardinal $\kappa < \pi w(X)$ there exists $k \in \mathbb{N}$
such that $\kappa \le \#\mathcal{F}_k$. -/
theorem exists_member_card_ge_of_hasSigmaDisjointPiBase_of_lt_piWeight
    {F : ℕ → Set (Set (ℕ → X))} {κ : Cardinal.{u}} (hPi : IsPiBase (⋃ n : ℕ, F n))
    (hX_unc : Cardinal.aleph0 < piWeight X) (hκ : κ < piWeight X) :
    ∃ k : ℕ, κ ≤ #↥(F k) :=
  let ⟨k, hk⟩ := exists_member_card_gt_of_hasSigmaDisjointPiBase_of_lt_piWeight hPi hX_unc hκ
  ⟨k, hk.le⟩

/-- If $\bigcup_{n \in \mathbb{N}} \mathcal{F}_n$ is a $\pi$-base of $\mathbb{N} \to X$ and
$\pi w(X)$ has uncountable cofinality ($\aleph_0 < (\pi w(X)).\mathrm{ord}.\mathrm{cof}$), then
there exists $n \in \mathbb{N}$ such that $\pi w(X) \le \#\mathcal{F}_n$. -/
theorem exists_member_card_ge_of_hasSigmaDisjointPiBase_of_lt_cof
    {F : ℕ → Set (Set (ℕ → X))} (hPi : IsPiBase (⋃ n : ℕ, F n))
    (hcof : Cardinal.aleph0 < (piWeight X).ord.cof) :
    ∃ n : ℕ, piWeight X ≤ #↥(F n) := by
  by_contra! hlt
  have hX_unc : Cardinal.aleph0 < piWeight X := hcof.trans_le (Ordinal.cof_ord_le (piWeight X))
  have h_sup_lt : (⨆ n : ULift.{u} ℕ, #↥(F n.down)) < piWeight X := by
    refine Cardinal.lift_iSup_lt_of_lt_cof_ord (β := ULift.{u} ℕ)
      (f := fun n : ULift.{u} ℕ ↦ #↥(F n.down)) ?_ (fun n ↦ hlt n.down)
    simpa [Cardinal.mk_uLift, Cardinal.mk_nat] using hcof
  obtain ⟨k, hk⟩ :=
    exists_member_card_gt_of_hasSigmaDisjointPiBase_of_lt_piWeight hPi hX_unc h_sup_lt
  exact not_lt_of_ge (le_ciSup Cardinal.bddAbove_of_small (ULift.up k)) hk

/-- Any topological space admitting a $\sigma$-disjoint $\pi$-base and having countable cellularity
($c(X) \le \aleph_0$) is separable. -/
theorem separableSpace_of_hasSigmaDisjointPiBase_of_cellularity_le_aleph0
    (hpi : HasSigmaDisjointPiBase X) (hccc : cellularity X ≤ Cardinal.aleph0) :
    SeparableSpace X := by
  obtain ⟨ℬ, hℬsig⟩ := hasSigmaDisjointPiBase_iff.mp hpi
  have hℬpi : IsPiBase ℬ := hℬsig.isPiBase
  obtain ⟨F, rfl, hFdisj⟩ := Set.isSigmaDisjointFamily_iff.mp hℬsig.isSigmaDisjointFamily
  have hF_cnt : ∀ n : ℕ, (F n).Countable := fun n ↦ by
    have hcell : IsCellularFamily (F n) := isCellularFamily_iff.mpr
      ⟨fun U hU ↦ ⟨hℬpi.isOpen (mem_iUnion.mpr ⟨n, hU⟩), hℬpi.nonempty (mem_iUnion.mpr ⟨n, hU⟩)⟩,
        hFdisj n⟩
    exact Cardinal.le_aleph0_iff_set_countable.mp
      ((card_le_cellularity_of_isCellularFamily hcell).trans hccc)
  have hℬ_cnt : (⋃ n : ℕ, F n).Countable := countable_iUnion hF_cnt
  have : Countable ↥(⋃ n : ℕ, F n) := hℬ_cnt.to_subtype
  choose f hf using fun U : ↥(⋃ n : ℕ, F n) ↦ hℬpi.nonempty U.property
  refine ⟨⟨range f, countable_range f, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro V hVopen hVne
  obtain ⟨U, hUℬ, hUV⟩ := hℬpi.exists_subset hVopen hVne
  exact ⟨f ⟨U, hUℬ⟩, hUV (hf ⟨U, hUℬ⟩), mem_range_self (⟨U, hUℬ⟩ : ↥(⋃ n : ℕ, F n))⟩

/-- Any topological space satisfying `TopologicalSpace.HasSuslinProperty` and admitting a
$\sigma$-disjoint $\pi$-base is separable. -/
theorem HasSuslinProperty.separableSpace_of_hasSigmaDisjointPiBase
    (hccc : HasSuslinProperty X) (hpi : HasSigmaDisjointPiBase X) :
    SeparableSpace X :=
  separableSpace_of_hasSigmaDisjointPiBase_of_cellularity_le_aleph0 hpi
    (hasSuslinProperty_iff.mp hccc)

end CellularityHatOnePointAndCofinality

section ProductHomeomorphismsAndDenseMetrizable

open Topology Set

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- The canonical head-tail splitting homeomorphism $(\mathbb{N} \to X) \simeq_t X \times
(\mathbb{N} \to X)$ sending $g$ to $(g(0),\, n \mapsto g(n + 1))$. -/
def natConsHomeomorph : (ℕ → X) ≃ₜ X × (ℕ → X) where
  toFun g := (g 0, fun n ↦ g (n + 1))
  invFun p n := Nat.casesOn n p.1 p.2
  left_inv g := by
    ext n
    cases n <;> rfl
  right_inv p := by
    rcases p with ⟨x, g⟩
    ext <;> rfl
  continuous_toFun :=
    (continuous_apply 0).prodMk (continuous_pi fun n ↦ continuous_apply (n + 1))
  continuous_invFun := by
    refine continuous_pi fun n ↦ ?_
    cases n with
    | zero => exact continuous_fst
    | succ n => exact (continuous_apply n).comp continuous_snd

variable (X) in
/-- Definitional unfolding of the underlying map of `TopologicalSpace.natConsHomeomorph`. -/
lemma natConsHomeomorph_def :
    (natConsHomeomorph X : (ℕ → X) → X × (ℕ → X)) = fun g ↦ (g 0, fun n ↦ g (n + 1)) :=
  rfl

@[simp, grind =]
lemma natConsHomeomorph_apply (g : ℕ → X) :
    natConsHomeomorph X g = (g 0, fun n ↦ g (n + 1)) :=
  rfl

@[simp, grind =]
lemma natConsHomeomorph_symm_apply_zero (p : X × (ℕ → X)) :
    (natConsHomeomorph X).symm p 0 = p.1 :=
  rfl

@[simp, grind =]
lemma natConsHomeomorph_symm_apply_succ (p : X × (ℕ → X)) (n : ℕ) :
    (natConsHomeomorph X).symm p (n + 1) = p.2 n :=
  rfl

/-- For any nonempty index type $\iota$, the constant diagonal map $X \to (\iota \to X)$ is a
topological embedding. -/
theorem isEmbedding_const_pi {ι : Type*} [Nonempty ι] :
    IsEmbedding (fun (x : X) (_ : ι) ↦ x) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcont : Continuous (fun (x : X) (_ : ι) ↦ x) := continuous_pi fun _ ↦ continuous_id
  have hcomp : (fun g : ι → X ↦ g i₀) ∘ (fun (x : X) (_ : ι) ↦ x) = id := rfl
  refine IsEmbedding.of_comp hcont (continuous_apply i₀) ?_
  rw [hcomp]
  exact IsEmbedding.id

/-- The constant-sequence diagonal map $X \to (\mathbb{N} \to X)$ is a topological embedding. -/
theorem isEmbedding_const_nat : IsEmbedding (fun (x : X) (_ : ℕ) ↦ x) :=
  isEmbedding_const_pi

/-- For $n \ge 1$, the constant diagonal map $X \to (\mathrm{Fin}\,n \to X)$ is a topological
embedding. -/
lemma isEmbedding_const_fin_pi {n : ℕ} (hn : 1 ≤ n) :
    IsEmbedding (fun (x : X) (_ : Fin n) ↦ x) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact isEmbedding_const_pi

/-- If a topological space $X$ is not $d$-separable, then $X$ has no dense metrizable subspace. -/
theorem not_hasDenseMetrizableSubspace_of_not_isDSeparable (h : ¬ IsDSeparable X) :
    ¬ HasDenseMetrizableSubspace X :=
  fun hd ↦ h hd.isDSeparable

/-- If the finite power $\mathrm{Fin}\,n \to X$ is not $d$-separable, then
$\mathrm{Fin}\,n \to X$ has no dense metrizable subspace. -/
theorem not_hasDenseMetrizableSubspace_fin_pi_of_not_isDSeparable {n : ℕ}
    (h : ¬ IsDSeparable (Fin n → X)) : ¬ HasDenseMetrizableSubspace (Fin n → X) :=
  not_hasDenseMetrizableSubspace_of_not_isDSeparable h

/-- The empty power $\mathrm{Fin}\,0 \to X$ of any topological space $X$ has a dense metrizable
subspace. -/
theorem hasDenseMetrizableSubspace_fin_zero_pi : HasDenseMetrizableSubspace (Fin 0 → X) :=
  MetrizableSpace.hasDenseMetrizableSubspace (Fin 0 → X)

/-- The empty power $\mathrm{Fin}\,0 \to X$ of any topological space $X$ is $d$-separable. -/
theorem isDSeparable_fin_zero_pi : IsDSeparable (Fin 0 → X) :=
  hasDenseMetrizableSubspace_fin_zero_pi.isDSeparable

/-- For every $n \in \mathbb{N}$, the finite Boolean power $\mathrm{Fin}\,n \to \mathrm{Bool}$ has
a dense metrizable subspace. -/
theorem hasDenseMetrizableSubspace_fin_pi_bool (n : ℕ) :
    HasDenseMetrizableSubspace (Fin n → Bool) :=
  MetrizableSpace.hasDenseMetrizableSubspace (Fin n → Bool)

/-- $\mathrm{Fin}\,1 \to X$ has a dense metrizable subspace if and only if $X$ does. -/
theorem hasDenseMetrizableSubspace_fin_one_pi_iff :
    HasDenseMetrizableSubspace (Fin 1 → X) ↔ HasDenseMetrizableSubspace X :=
  (Homeomorph.funUnique (Fin 1) X).hasDenseMetrizableSubspace_iff

/-- $\mathrm{Fin}\,1 \to X$ is $d$-separable if and only if $X$ is $d$-separable. -/
theorem isDSeparable_fin_one_pi_iff : IsDSeparable (Fin 1 → X) ↔ IsDSeparable X :=
  (Homeomorph.funUnique (Fin 1) X).isDSeparable_iff

/-- $\mathrm{Fin}\,2 \to X$ has a dense metrizable subspace if and only if $X \times X$ does. -/
theorem hasDenseMetrizableSubspace_fin_two_pi_iff :
    HasDenseMetrizableSubspace (Fin 2 → X) ↔ HasDenseMetrizableSubspace (X × X) :=
  (Homeomorph.piFinTwo (fun _ ↦ X)).hasDenseMetrizableSubspace_iff

/-- $\mathrm{Fin}\,2 \to X$ has a $\sigma$-disjoint $\pi$-base if and only if $X \times X$ does. -/
theorem hasSigmaDisjointPiBase_fin_two_pi_iff :
    HasSigmaDisjointPiBase (Fin 2 → X) ↔ HasSigmaDisjointPiBase (X × X) :=
  (Homeomorph.piFinTwo (fun _ ↦ X)).hasSigmaDisjointPiBase_iff

end ProductHomeomorphismsAndDenseMetrizable

section InfiniteTailProjections

open Topology Set

/-- Canonical embedding $\mathbb{N} \times \mathbb{N} \hookrightarrow I$ into an infinite type $I$
via Cantor pairing composed with `Infinite.natEmbedding I`. -/
noncomputable def natPairEmb (I : Type*) [Infinite I] : ℕ × ℕ ↪ I :=
  Nat.pairEquiv.toEmbedding.trans (Infinite.natEmbedding I)

/-- Definitional unfolding of `TopologicalSpace.natPairEmb`. -/
lemma natPairEmb_def (I : Type*) [Infinite I] :
    natPairEmb I = Nat.pairEquiv.toEmbedding.trans (Infinite.natEmbedding I) :=
  rfl

@[simp, grind =]
lemma natPairEmb_apply (I : Type*) [Infinite I] (p : ℕ × ℕ) :
    natPairEmb I p = Infinite.natEmbedding I (Nat.pairEquiv p) :=
  rfl

/-- The $n$-th exhaustion subset $A_n \subseteq I$ of an infinite index set $I$, obtained by
removing all pairs $(m, j)$ with $m \ge n$ along `TopologicalSpace.natPairEmb`. -/
def infiniteTailCompl (I : Type*) [Infinite I] (n : ℕ) : Set I :=
  {i : I | ∀ m ≥ n, ∀ j : ℕ, i ≠ natPairEmb I (m, j)}

/-- Definitional unfolding of `TopologicalSpace.infiniteTailCompl`. -/
lemma infiniteTailCompl_def (I : Type*) [Infinite I] (n : ℕ) :
    infiniteTailCompl I n = {i : I | ∀ m ≥ n, ∀ j : ℕ, i ≠ natPairEmb I (m, j)} :=
  rfl

@[simp, grind =]
lemma mem_infiniteTailCompl_iff {I : Type*} [Infinite I] {n : ℕ} {i : I} :
    i ∈ infiniteTailCompl I n ↔ ∀ m ≥ n, ∀ j : ℕ, i ≠ natPairEmb I (m, j) :=
  Iff.rfl

/-- The $n$-th tail sequence $j \mapsto \mathrm{natPairEmb}\,I\,(n, j)$ in the complement
$I \setminus A_n$. -/
noncomputable def infiniteTailSeq (I : Type*) [Infinite I] (n j : ℕ) : I :=
  natPairEmb I (n, j)

/-- Definitional unfolding of `TopologicalSpace.infiniteTailSeq`. -/
lemma infiniteTailSeq_def (I : Type*) [Infinite I] (n : ℕ) :
    infiniteTailSeq I n = fun j ↦ natPairEmb I (n, j) :=
  rfl

/-- Pointwise evaluation of `TopologicalSpace.infiniteTailSeq`. -/
@[simp, grind =]
lemma infiniteTailSeq_apply (I : Type*) [Infinite I] (n j : ℕ) :
    infiniteTailSeq I n j = natPairEmb I (n, j) :=
  rfl

/-- For every $n, j \in \mathbb{N}$, `infiniteTailSeq I n j` lies outside
`infiniteTailCompl I n`. -/
lemma infiniteTailSeq_notMem_infiniteTailCompl (I : Type*) [Infinite I] (n j : ℕ) :
    infiniteTailSeq I n j ∉ infiniteTailCompl I n :=
  fun h ↦ h n le_rfl j rfl

/-- For each $n \in \mathbb{N}$, the sequence `infiniteTailSeq I n : ℕ → I` is injective. -/
lemma infiniteTailSeq_injective (I : Type*) [Infinite I] (n : ℕ) :
    Function.Injective (infiniteTailSeq I n) := fun _ _ h ↦
  (Prod.mk.inj ((natPairEmb I).injective h)).2

/-- The sequence of subsets `infiniteTailCompl I : ℕ → Set I` is monotone increasing. -/
lemma infiniteTailCompl_mono (I : Type*) [Infinite I] : Monotone (infiniteTailCompl I) :=
  fun _ _ hle _ hi m hm j ↦ hi m (hle.trans hm) j

/-- Every element $i \in I$ belongs to `infiniteTailCompl I n` for some $n \in \mathbb{N}$. -/
lemma exists_mem_infiniteTailCompl (I : Type*) [Infinite I] (i : I) :
    ∃ n : ℕ, i ∈ infiniteTailCompl I n := by
  by_cases h : ∃ p : ℕ × ℕ, i = natPairEmb I p
  · rcases h with ⟨⟨m₀, j₀⟩, rfl⟩
    refine ⟨m₀ + 1, fun m hm j heq ↦ ?_⟩
    have hm_eq : m₀ = m := (Prod.mk.inj ((natPairEmb I).injective heq)).1
    omega
  · exact ⟨0, fun m _ j heq ↦ h ⟨(m, j), heq⟩⟩

/-- Every finite subset $s \subseteq I$ is contained in `infiniteTailCompl I n` for some
$n \in \mathbb{N}$. -/
lemma exists_finset_subset_infiniteTailCompl (I : Type*) [Infinite I] (s : Finset I) :
    ∃ n : ℕ, (s : Set I) ⊆ infiniteTailCompl I n := by
  choose f hf using exists_mem_infiniteTailCompl I
  exact ⟨s.sup f, fun i hi ↦ infiniteTailCompl_mono I (Finset.le_sup (Finset.mem_coe.mp hi)) (hf i)⟩

/-- Coordinate projection $(I \to Y) \to (\mathbb{N} \to Y)$ along `infiniteTailSeq I n`. -/
noncomputable def infiniteTailProj (I : Type*) (Y : Type*) [Infinite I] (n : ℕ) (y : I → Y)
    (j : ℕ) : Y :=
  y (infiniteTailSeq I n j)

/-- Definitional unfolding of `TopologicalSpace.infiniteTailProj`. -/
lemma infiniteTailProj_def (I : Type*) (Y : Type*) [Infinite I] (n : ℕ) :
    infiniteTailProj I Y n = fun y j ↦ y (infiniteTailSeq I n j) :=
  rfl

/-- Pointwise evaluation of `TopologicalSpace.infiniteTailProj`. -/
@[simp, grind =]
lemma infiniteTailProj_apply (I : Type*) (Y : Type*) [Infinite I] (n : ℕ) (y : I → Y) (j : ℕ) :
    infiniteTailProj I Y n y j = y (infiniteTailSeq I n j) :=
  rfl

/-- The coordinate projection `infiniteTailProj I Y n : (I → Y) → (ℕ → Y)` is continuous. -/
lemma continuous_infiniteTailProj (I : Type*) (Y : Type*) [TopologicalSpace Y] [Infinite I]
    (n : ℕ) : Continuous (infiniteTailProj I Y n) :=
  continuous_pi fun j ↦ continuous_apply (infiniteTailSeq I n j)

/-- The coordinate projection `infiniteTailProj I Y n : (I → Y) → (ℕ → Y)` is surjective. -/
theorem surjective_infiniteTailProj (I : Type*) (Y : Type*) [Infinite I] (n : ℕ) :
    Function.Surjective (infiniteTailProj I Y n) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · intro z
    exact isEmptyElim (z 0)
  · exact (infiniteTailSeq_injective I n).surjective_comp_right

/-- The coordinate projection `infiniteTailProj I Y n : (I → Y) → (ℕ → Y)` is an open map. -/
theorem isOpenMap_infiniteTailProj (I : Type*) (Y : Type*) [TopologicalSpace Y] [Infinite I]
    (n : ℕ) : IsOpenMap (infiniteTailProj I Y n) := by
  classical
  let e₁ := Homeomorph.piEquivPiSubtypeProd (· ∈ Set.range (infiniteTailSeq I n)) (fun _ : I ↦ Y)
  let e₂ := (Homeomorph.piCongrLeft (Y := fun _ ↦ Y)
    (Equiv.ofInjective (infiniteTailSeq I n) (infiniteTailSeq_injective I n))).symm
  have heq : infiniteTailProj I Y n = (e₂ ∘ Prod.fst) ∘ e₁ := by
    ext y j
    simp only [infiniteTailProj_apply, Function.comp_apply, e₁, e₂,
      Homeomorph.piEquivPiSubtypeProd_apply, Homeomorph.piCongrLeft_symm_apply,
      Equiv.ofInjective_apply]
  rw [heq]
  exact (e₂.isOpenMap.comp isOpenMap_fst).comp e₁.isOpenMap

end InfiniteTailProjections

end TopologicalSpace

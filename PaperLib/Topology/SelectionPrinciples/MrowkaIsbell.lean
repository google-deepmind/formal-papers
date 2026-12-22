module

public import PaperLib.Topology.Compactness.CountablyParacompact

/-!
# Almost Disjoint Families and Mrówka–Isbell $\Psi$-Spaces

Almost disjoint and maximal almost disjoint (MAD) families on $\mathbb{N}$, Zorn extension of the
canonical binary-tree almost disjoint family to a continuum-sized MAD family, and the
Mrówka–Isbell space $\Psi(\mathcal{A})$ with its separation, zero-dimensionality, feeble
compactness, pseudocompactness, and non-countable-compactness properties.

## Main declarations

- `Topology.IsAlmostDisjointFamily`, `Topology.IsMaximalAlmostDisjointFamily`: almost disjoint and
  MAD families on $\mathbb{N}$ (with `_def`/`_iff` APIs).
- `Topology.treeBranchSet`, `Topology.treeBranchFamily`, `Topology.exists_madFamily_superset`,
  `Topology.continuumMadFamily`, `Topology.baireToContinuumMadFamily`: binary-tree almost disjoint
  family, Zorn extension to a MAD family, and an embedding $\mathbb{N}^{\mathbb{N}} \hookrightarrow
  \mathrm{continuumMadFamily}$.
- `Topology.PsiSpace`, `Topology.PsiSpace.nat`, `Topology.PsiSpace.rem`,
  `Topology.instTopologicalSpacePsiSpace`, `Topology.isClopen_singleton_nat`,
  `Topology.psiBasicNbhd`, `Topology.isClopen_psiBasicNbhd`: $\Psi(\mathcal{A})$ and its clopen
  neighborhood basis.
- `Topology.instInfinitePsiSpace`, `Topology.t2Space_psiSpace`,
  `Topology.zeroDimensionalSpace_psiSpace`, `Topology.isClosed_image_rem`,
  `Topology.feeblyCompactSpace_psiSpace`, `Topology.isPseudocompact_psiSpace`,
  `Topology.not_countablyCompactSpace_psiSpace`: topological properties of $\Psi(\mathcal{A})$.
- `Topology.exists_isAlmostDisjointFamily`, `Topology.exists_not_isAlmostDisjointFamily`,
  `Topology.exists_isMaximalAlmostDisjointFamily`,
  `Topology.exists_infinite_isAlmostDisjointFamily_not_maximal`: non-vacuity and sharpness
  witnesses.
-/

public section

open Filter Function Set

namespace Topology

section AlmostDisjointFamilies

/-- A family $\mathcal{A}$ of subsets of $\mathbb{N}$ is *almost disjoint* if every member is
infinite and any two distinct members have finite intersection. -/
def IsAlmostDisjointFamily (𝒜 : Set (Set ℕ)) : Prop :=
  (∀ A ∈ 𝒜, A.Infinite) ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).Finite

lemma isAlmostDisjointFamily_def (𝒜 : Set (Set ℕ)) :
    IsAlmostDisjointFamily 𝒜 ↔
      (∀ A ∈ 𝒜, A.Infinite) ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).Finite := Iff.rfl

@[simp, grind =] theorem isAlmostDisjointFamily_iff (𝒜 : Set (Set ℕ)) :
    IsAlmostDisjointFamily 𝒜 ↔
      (∀ A ∈ 𝒜, A.Infinite) ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).Finite := Iff.rfl

/-- A family $\mathcal{A}$ of subsets of $\mathbb{N}$ is *maximal almost disjoint* (MAD) if it is
an infinite almost disjoint family meeting every infinite subset of $\mathbb{N}$ in an infinite set.
-/
def IsMaximalAlmostDisjointFamily (𝒜 : Set (Set ℕ)) : Prop :=
  IsAlmostDisjointFamily 𝒜 ∧ 𝒜.Infinite ∧ ∀ S : Set ℕ, S.Infinite → ∃ A ∈ 𝒜, (S ∩ A).Infinite

lemma isMaximalAlmostDisjointFamily_def (𝒜 : Set (Set ℕ)) :
    IsMaximalAlmostDisjointFamily 𝒜 ↔
      IsAlmostDisjointFamily 𝒜 ∧ 𝒜.Infinite ∧
        ∀ S : Set ℕ, S.Infinite → ∃ A ∈ 𝒜, (S ∩ A).Infinite := Iff.rfl

@[simp, grind =] theorem isMaximalAlmostDisjointFamily_iff (𝒜 : Set (Set ℕ)) :
    IsMaximalAlmostDisjointFamily 𝒜 ↔
      ((∀ A ∈ 𝒜, A.Infinite) ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).Finite) ∧
        𝒜.Infinite ∧ ∀ S : Set ℕ, S.Infinite → ∃ A ∈ 𝒜, (S ∩ A).Infinite := Iff.rfl

variable {𝒜 ℬ : Set (Set ℕ)}

/-- Every member of an almost disjoint family on $\mathbb{N}$ is infinite. -/
theorem IsAlmostDisjointFamily.infinite_of_mem
    (h𝒜 : IsAlmostDisjointFamily 𝒜) {A : Set ℕ} (hA : A ∈ 𝒜) : A.Infinite := h𝒜.1 A hA

/-- Any two distinct members of an almost disjoint family have finite intersection. -/
theorem IsAlmostDisjointFamily.finite_inter
    (h𝒜 : IsAlmostDisjointFamily 𝒜) {A B : Set ℕ} (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) (hne : A ≠ B) :
    (A ∩ B).Finite := h𝒜.2 A hA B hB hne

/-- Any subfamily of an almost disjoint family on $\mathbb{N}$ is almost disjoint. -/
theorem IsAlmostDisjointFamily.mono
    (hℬ : IsAlmostDisjointFamily ℬ) (hsub : 𝒜 ⊆ ℬ) : IsAlmostDisjointFamily 𝒜 :=
  ⟨fun _ hA ↦ hℬ.1 _ (hsub hA), fun _ hA _ hB hne ↦ hℬ.2 _ (hsub hA) _ (hsub hB) hne⟩

/-- Every MAD family on $\mathbb{N}$ is an almost disjoint family. -/
theorem IsMaximalAlmostDisjointFamily.isAlmostDisjointFamily
    (h𝒜 : IsMaximalAlmostDisjointFamily 𝒜) : IsAlmostDisjointFamily 𝒜 := h𝒜.1

/-- Every MAD family on $\mathbb{N}$ is infinite. -/
theorem IsMaximalAlmostDisjointFamily.infinite
    (h𝒜 : IsMaximalAlmostDisjointFamily 𝒜) : 𝒜.Infinite := h𝒜.2.1

/-- Every infinite subset of $\mathbb{N}$ meets some member of a MAD family in an infinite set. -/
theorem IsMaximalAlmostDisjointFamily.exists_infinite_inter
    (h𝒜 : IsMaximalAlmostDisjointFamily 𝒜) {S : Set ℕ} (hS : S.Infinite) :
    ∃ A ∈ 𝒜, (S ∩ A).Infinite := h𝒜.2.2 S hS

end AlmostDisjointFamilies

section TreeAndContinuumMadFamily

/-- Codes of finite initial segments of an infinite binary branch
$\alpha : \mathbb{N} \to \mathrm{Bool}$. -/
def treeBranchSet (α : ℕ → Bool) : Set ℕ :=
  Set.range (fun n ↦ Encodable.encode (List.ofFn (fun i : Fin n ↦ α i)))

lemma treeBranchSet_def (α : ℕ → Bool) :
    treeBranchSet α =
      Set.range (fun n ↦ Encodable.encode (List.ofFn (fun i : Fin n ↦ α i))) := by rfl

@[simp, grind =] theorem mem_treeBranchSet {α : ℕ → Bool} {m : ℕ} :
    m ∈ treeBranchSet α ↔ ∃ n : ℕ, Encodable.encode (List.ofFn (fun i : Fin n ↦ α i)) = m :=
  Iff.rfl

/-- Every binary-tree branch set `treeBranchSet α` is infinite. -/
theorem treeBranchSet_infinite (α : ℕ → Bool) : (treeBranchSet α).Infinite :=
  Set.infinite_range_of_injective fun _ _ hmn ↦ by
    simpa using congr_arg List.length (Encodable.encode_injective hmn)

/-- Distinct binary branches determine branch sets with finite intersection. -/
theorem treeBranchSet_inter_finite {α β : ℕ → Bool} (h : α ≠ β) :
    (treeBranchSet α ∩ treeBranchSet β).Finite := by
  have ⟨k, hk⟩ : ∃ k : ℕ, α k ≠ β k := by by_contra hall; push Not at hall; exact h (funext hall)
  refine ((Set.finite_Iic k).image
    (fun n ↦ Encodable.encode (List.ofFn (fun i : Fin n ↦ α i)))).subset ?_
  rintro x ⟨⟨m, rfl⟩, ⟨n, hnm⟩⟩
  have hlist : List.ofFn (fun i : Fin n ↦ β i) = List.ofFn (fun i : Fin m ↦ α i) :=
    Encodable.encode_injective hnm
  have hlen : n = m := by simpa using congr_arg List.length hlist
  subst hlen
  refine ⟨n, ?_, rfl⟩
  by_contra hgt
  have hget := congr_arg (fun l : List Bool ↦ l[k]?) hlist
  simp only [List.getElem?_eq_getElem
      (by simpa using Nat.lt_of_not_ge hgt : k < (List.ofFn _).length),
    List.getElem_ofFn, Option.some.injEq] at hget
  exact hk hget.symm

/-- The assignment $\alpha \mapsto \mathrm{treeBranchSet}\,\alpha$ is injective. -/
theorem treeBranchSet_injective : Injective treeBranchSet := fun α β hαβ ↦ by
  by_contra hne
  exact treeBranchSet_infinite α (by simpa [hαβ] using treeBranchSet_inter_finite hne)

/-- The canonical almost disjoint family of size $\mathfrak{c}$ indexed by
$\mathbb{N} \to \mathrm{Bool}$. -/
def treeBranchFamily : Set (Set ℕ) := Set.range treeBranchSet

lemma treeBranchFamily_def : treeBranchFamily = Set.range treeBranchSet := by rfl

@[simp, grind =] theorem mem_treeBranchFamily {A : Set ℕ} :
    A ∈ treeBranchFamily ↔ ∃ α : ℕ → Bool, treeBranchSet α = A := Iff.rfl

/-- The binary-tree family `treeBranchFamily` is an almost disjoint family on $\mathbb{N}$. -/
theorem isAlmostDisjointFamily_treeBranchFamily : IsAlmostDisjointFamily treeBranchFamily :=
  ⟨by rintro _ ⟨α, rfl⟩; exact treeBranchSet_infinite α,
   by rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ hne
      exact treeBranchSet_inter_finite fun h ↦ hne (congr_arg treeBranchSet h)⟩

/-- The binary-tree almost disjoint family `treeBranchFamily` is infinite. -/
theorem infinite_treeBranchFamily : treeBranchFamily.Infinite :=
  Set.infinite_range_of_injective treeBranchSet_injective

/-- Every infinite almost disjoint family on $\mathbb{N}$ extends to a MAD family. -/
theorem exists_madFamily_superset {𝒜 : Set (Set ℕ)}
    (h𝒜 : IsAlmostDisjointFamily 𝒜) (hinf : 𝒜.Infinite) :
    ∃ ℳ : Set (Set ℕ), 𝒜 ⊆ ℳ ∧ IsMaximalAlmostDisjointFamily ℳ := by
  let S : Set (Set (Set ℕ)) := {ℬ | 𝒜 ⊆ ℬ ∧ IsAlmostDisjointFamily ℬ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub :=
    fun c hc hch ⟨ℬ₀, hℬ₀⟩ ↦ ⟨⋃₀ c, ⟨(hc hℬ₀).1.trans (subset_sUnion_of_mem hℬ₀),
      fun A ⟨ℬ, hℬ, hAℬ⟩ ↦ (hc hℬ).2.1 A hAℬ,
      fun A ⟨ℬ₁, hℬ₁, hA⟩ B ⟨ℬ₂, hℬ₂, hB⟩ hne ↦ by
        rcases hch.total hℬ₁ hℬ₂ with hsub | hsub
        · exact (hc hℬ₂).2.2 A (hsub hA) B hB hne
        · exact (hc hℬ₁).2.2 A hA B (hsub hB) hne⟩,
      fun _ hs ↦ subset_sUnion_of_mem hs⟩
  obtain ⟨ℳ, h𝒜ℳ, hmax⟩ := zorn_subset_nonempty S hchain 𝒜 ⟨Subset.rfl, h𝒜⟩
  refine ⟨ℳ, h𝒜ℳ, hmax.prop.2, hinf.mono h𝒜ℳ, fun T hTinf ↦ ?_⟩
  by_contra hfin; push Not at hfin
  have hTnot : T ∉ ℳ := fun hTℳ ↦ hTinf (by simpa using hfin T hTℳ)
  have hℳ' : insert T ℳ ∈ S := ⟨h𝒜ℳ.trans (subset_insert T ℳ),
    by rintro A (rfl | hA); exacts [hTinf, hmax.prop.2.1 A hA],
    by rintro A (rfl | hA) B (rfl | hB) hne
       · exact (hne rfl).elim
       · exact hfin B hB
       · simpa [Set.inter_comm] using hfin A hA
       · exact hmax.prop.2.2 A hA B hB hne⟩
  exact hTnot (hmax.le_of_ge hℳ' (subset_insert T ℳ) (mem_insert T ℳ))

/-- A fixed maximal almost disjoint family on $\mathbb{N}$ extending `treeBranchFamily`. -/
noncomputable def continuumMadFamily : Set (Set ℕ) :=
  (exists_madFamily_superset isAlmostDisjointFamily_treeBranchFamily
    infinite_treeBranchFamily).choose

/-- `treeBranchFamily` is contained in `continuumMadFamily`. -/
theorem treeBranchFamily_subset_continuumMadFamily : treeBranchFamily ⊆ continuumMadFamily :=
  (exists_madFamily_superset isAlmostDisjointFamily_treeBranchFamily
    infinite_treeBranchFamily).choose_spec.1

/-- `continuumMadFamily` is a maximal almost disjoint family on $\mathbb{N}$. -/
theorem isMaximalAlmostDisjointFamily_continuumMadFamily :
    IsMaximalAlmostDisjointFamily continuumMadFamily :=
  (exists_madFamily_superset isAlmostDisjointFamily_treeBranchFamily
    infinite_treeBranchFamily).choose_spec.2

/-- Explicit injection from Baire space $\mathbb{N}^{\mathbb{N}}$ into `continuumMadFamily`,
witnessing $|\mathrm{continuumMadFamily}| = \mathfrak{c}$. -/
noncomputable def baireToContinuumMadFamily : (ℕ → ℕ) ↪ continuumMadFamily where
  toFun f := ⟨treeBranchSet (fun k ↦ decide (f (Nat.unpair k).1 = (Nat.unpair k).2)),
    treeBranchFamily_subset_continuumMadFamily ⟨_, rfl⟩⟩
  inj' f g hfg := by
    have hbranch := treeBranchSet_injective (Subtype.mk.inj hfg)
    funext n
    have hk := congr_fun hbranch (Nat.pair n (f n))
    simp only [Nat.unpair_pair, decide_true] at hk
    exact (of_decide_eq_true hk.symm).symm

end TreeAndContinuumMadFamily

section MrowkaIsbellSpace

/-- Underlying type of the Mrówka–Isbell space $\Psi(\mathcal{A}) := \mathbb{N} \oplus \mathcal{A}$
associated to a family $\mathcal{A}$ of subsets of $\mathbb{N}$. -/
@[expose] def PsiSpace (𝒜 : Set (Set ℕ)) : Type := ℕ ⊕ 𝒜

namespace PsiSpace

variable {𝒜 : Set (Set ℕ)}

/-- Inclusion of an isolated natural number $n \in \mathbb{N}$ into $\Psi(\mathcal{A})$. -/
@[expose] def nat (n : ℕ) : PsiSpace 𝒜 := Sum.inl n

/-- Inclusion of a remainder point $A \in \mathcal{A}$ into $\Psi(\mathcal{A})$. -/
@[expose] def rem (A : 𝒜) : PsiSpace 𝒜 := Sum.inr A

lemma nat_def (n : ℕ) : (nat n : PsiSpace 𝒜) = Sum.inl n := rfl

lemma rem_def (A : 𝒜) : (rem A : PsiSpace 𝒜) = Sum.inr A := rfl

@[simp, grind =] lemma nat_inj {m n : ℕ} : (nat m : PsiSpace 𝒜) = nat n ↔ m = n :=
  Sum.inl_injective.eq_iff

@[simp, grind =] lemma rem_inj {A B : 𝒜} : (rem A : PsiSpace 𝒜) = rem B ↔ A = B :=
  Sum.inr_injective.eq_iff

@[simp] lemma nat_ne_rem (n : ℕ) (A : 𝒜) : (nat n : PsiSpace 𝒜) ≠ rem A := Sum.inl_ne_inr

@[simp] lemma rem_ne_nat (A : 𝒜) (n : ℕ) : (rem A : PsiSpace 𝒜) ≠ nat n := Sum.inr_ne_inl

/-- The inclusion `PsiSpace.nat` is injective. -/
theorem nat_injective : Injective (nat (𝒜 := 𝒜)) := fun _ _ ↦ nat_inj.mp

/-- The inclusion `PsiSpace.rem` is injective. -/
theorem rem_injective : Injective (rem (𝒜 := 𝒜)) := fun _ _ ↦ rem_inj.mp

/-- Every point of $\Psi(\mathcal{A})$ is either `PsiSpace.nat n` or `PsiSpace.rem A`. -/
theorem eq_nat_or_rem (x : PsiSpace 𝒜) : (∃ n : ℕ, x = nat n) ∨ (∃ A : 𝒜, x = rem A) := by
  cases x with | inl n => exact Or.inl ⟨n, rfl⟩ | inr A => exact Or.inr ⟨A, rfl⟩

end PsiSpace

/-- The Mrówka–Isbell topology on $\Psi(\mathcal{A})$: $U$ is open iff whenever $A \in \mathcal{A}$
lies in $U$, all but finitely many $n \in A$ satisfy $n \in U$. -/
instance instTopologicalSpacePsiSpace (𝒜 : Set (Set ℕ)) : TopologicalSpace (PsiSpace 𝒜) where
  IsOpen U := ∀ A : 𝒜, PsiSpace.rem A ∈ U → {n : ℕ | n ∈ (A : Set ℕ) ∧ PsiSpace.nat n ∉ U}.Finite
  isOpen_univ _ _ := by simp
  isOpen_inter U V hU hV A hA := ((hU A hA.1).union (hV A hA.2)).subset fun n ⟨hnA, hnUV⟩ ↦ by
    by_cases hnU : PsiSpace.nat n ∈ U
    · exact Or.inr ⟨hnA, fun hnV ↦ hnUV ⟨hnU, hnV⟩⟩
    · exact Or.inl ⟨hnA, hnU⟩
  isOpen_sUnion S hS A hA := by
    obtain ⟨U, hUS, hAU⟩ := Set.mem_sUnion.mp hA
    exact (hS U hUS A hAU).subset fun n ⟨hnA, hnS⟩ ↦
      ⟨hnA, fun hnU ↦ hnS (Set.mem_sUnion.mpr ⟨U, hUS, hnU⟩)⟩

/-- `PsiSpace 𝒜` is always infinite via the inclusion of $\mathbb{N}$. -/
instance instInfinitePsiSpace (𝒜 : Set (Set ℕ)) : Infinite (PsiSpace 𝒜) :=
  Infinite.of_injective PsiSpace.nat PsiSpace.nat_injective

variable {𝒜 : Set (Set ℕ)}

/-- Openness characterization for subsets of `PsiSpace 𝒜`. -/
@[grind =] theorem isOpen_psiSpace_iff {U : Set (PsiSpace 𝒜)} :
    IsOpen U ↔
      ∀ A : 𝒜, PsiSpace.rem A ∈ U → {n : ℕ | n ∈ (A : Set ℕ) ∧ PsiSpace.nat n ∉ U}.Finite := Iff.rfl

/-- Every singleton `{PsiSpace.nat n}` is clopen in `PsiSpace 𝒜`. -/
theorem isClopen_singleton_nat (n : ℕ) : IsClopen ({PsiSpace.nat n} : Set (PsiSpace 𝒜)) :=
  ⟨by rw [← isOpen_compl_iff, isOpen_psiSpace_iff]; intro A _
      exact (Set.finite_singleton n).subset fun m ⟨_, hm⟩ ↦ by simpa [PsiSpace.nat_inj] using hm,
   by rw [isOpen_psiSpace_iff]; intro A hA; simp at hA⟩

/-- Basic neighborhood $\{A\} \cup (A \setminus F)$ of a remainder point $A \in \mathcal{A}$ in
$\Psi(\mathcal{A})$. -/
def psiBasicNbhd (A : 𝒜) (F : Set ℕ) : Set (PsiSpace 𝒜) :=
  {PsiSpace.rem A} ∪ (PsiSpace.nat '' ((A : Set ℕ) \ F))

lemma psiBasicNbhd_def (A : 𝒜) (F : Set ℕ) :
    psiBasicNbhd A F = {PsiSpace.rem A} ∪ (PsiSpace.nat '' ((A : Set ℕ) \ F)) := by rfl

@[simp, grind =] theorem mem_psiBasicNbhd_nat {A : 𝒜} {F : Set ℕ} {n : ℕ} :
    PsiSpace.nat n ∈ psiBasicNbhd A F ↔ n ∈ (A : Set ℕ) ∧ n ∉ F := by simp [psiBasicNbhd]

@[simp, grind =] theorem mem_psiBasicNbhd_rem {A B : 𝒜} {F : Set ℕ} :
    PsiSpace.rem B ∈ psiBasicNbhd A F ↔ B = A := by simp [psiBasicNbhd]

/-- Every remainder point $A$ belongs to its basic neighborhood `psiBasicNbhd A F`. -/
theorem rem_mem_psiBasicNbhd (A : 𝒜) (F : Set ℕ) :
    PsiSpace.rem A ∈ psiBasicNbhd A F := mem_psiBasicNbhd_rem.mpr rfl

/-- For any finite set $F \subseteq \mathbb{N}$, `psiBasicNbhd A F` is open in `PsiSpace 𝒜`. -/
theorem isOpen_psiBasicNbhd (A : 𝒜) {F : Set ℕ} (hF : F.Finite) : IsOpen (psiBasicNbhd A F) := by
  rw [isOpen_psiSpace_iff]; intro B hB; obtain rfl : B = A := mem_psiBasicNbhd_rem.mp hB
  exact hF.subset fun n ⟨hnA, hnot⟩ ↦ by
    by_contra hnF; exact hnot (mem_psiBasicNbhd_nat.mpr ⟨hnA, hnF⟩)

/-- For an almost disjoint family $\mathcal{A}$, `psiBasicNbhd A F` is closed in `PsiSpace 𝒜`. -/
theorem isClosed_psiBasicNbhd (h𝒜 : IsAlmostDisjointFamily 𝒜) (A : 𝒜) (F : Set ℕ) :
    IsClosed (psiBasicNbhd A F) := by
  rw [← isOpen_compl_iff, isOpen_psiSpace_iff]; intro B hB
  have hne : (A : Set ℕ) ≠ (B : Set ℕ) := fun h ↦ hB (mem_psiBasicNbhd_rem.mpr (Subtype.ext h.symm))
  exact (h𝒜.finite_inter A.property B.property hne).subset fun n ⟨hnB, hnV⟩ ↦ by
    simp only [Set.mem_compl_iff, not_not, mem_psiBasicNbhd_nat] at hnV; exact ⟨hnV.1, hnB⟩

/-- For an almost disjoint family $\mathcal{A}$ and finite $F \subseteq \mathbb{N}$,
`psiBasicNbhd A F` is clopen in `PsiSpace 𝒜`. -/
theorem isClopen_psiBasicNbhd (h𝒜 : IsAlmostDisjointFamily 𝒜) (A : 𝒜) {F : Set ℕ}
    (hF : F.Finite) : IsClopen (psiBasicNbhd A F) :=
  ⟨isClosed_psiBasicNbhd h𝒜 A F, isOpen_psiBasicNbhd A hF⟩

/-- For an almost disjoint family $\mathcal{A}$, `PsiSpace 𝒜` is Hausdorff. -/
theorem t2Space_psiSpace (h𝒜 : IsAlmostDisjointFamily 𝒜) : T2Space (PsiSpace 𝒜) := ⟨fun x y hxy ↦ by
  rcases PsiSpace.eq_nat_or_rem x with ⟨m, rfl⟩ | ⟨A, rfl⟩ <;>
    rcases PsiSpace.eq_nat_or_rem y with ⟨n, rfl⟩ | ⟨B, rfl⟩
  · exact ⟨{PsiSpace.nat m}, {PsiSpace.nat n}, (isClopen_singleton_nat m).isOpen,
      (isClopen_singleton_nat n).isOpen, rfl, rfl, Set.disjoint_singleton.mpr hxy⟩
  · refine ⟨{PsiSpace.nat m}, psiBasicNbhd B {m}, (isClopen_singleton_nat m).isOpen,
      isOpen_psiBasicNbhd B (Set.finite_singleton m), rfl, rem_mem_psiBasicNbhd B _, ?_⟩
    rw [Set.disjoint_singleton_left, mem_psiBasicNbhd_nat]; exact fun h ↦ h.2 rfl
  · refine ⟨psiBasicNbhd A {n}, {PsiSpace.nat n},
      isOpen_psiBasicNbhd A (Set.finite_singleton n), (isClopen_singleton_nat n).isOpen,
      rem_mem_psiBasicNbhd A _, rfl, ?_⟩
    rw [Set.disjoint_singleton_right, mem_psiBasicNbhd_nat]; exact fun h ↦ h.2 rfl
  · have hF : ((A : Set ℕ) ∩ (B : Set ℕ)).Finite :=
      h𝒜.finite_inter A.property B.property fun h ↦ hxy (congr_arg PsiSpace.rem (Subtype.ext h))
    refine ⟨psiBasicNbhd A ((A : Set ℕ) ∩ (B : Set ℕ)),
      psiBasicNbhd B ((A : Set ℕ) ∩ (B : Set ℕ)),
      isOpen_psiBasicNbhd A hF, isOpen_psiBasicNbhd B hF,
      rem_mem_psiBasicNbhd A _, rem_mem_psiBasicNbhd B _, Set.disjoint_left.mpr fun z hzA hzB ↦ ?_⟩
    rcases PsiSpace.eq_nat_or_rem z with ⟨k, rfl⟩ | ⟨C, rfl⟩
    · exact (mem_psiBasicNbhd_nat.mp hzA).2
        ⟨(mem_psiBasicNbhd_nat.mp hzA).1, (mem_psiBasicNbhd_nat.mp hzB).1⟩
    · exact hxy (by rw [← mem_psiBasicNbhd_rem.mp hzA, mem_psiBasicNbhd_rem.mp hzB])⟩

/-- For an almost disjoint family $\mathcal{A}$, `PsiSpace 𝒜` is zero-dimensional. -/
theorem zeroDimensionalSpace_psiSpace (h𝒜 : IsAlmostDisjointFamily 𝒜) :
    ZeroDimensionalSpace (PsiSpace 𝒜) :=
  zeroDimensionalSpace_iff_nhds_hasBasis_isClopen.mpr fun x ↦
    Filter.hasBasis_iff.mpr fun U ↦ ⟨fun hU ↦ by
      obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp hU
      rcases PsiSpace.eq_nat_or_rem x with ⟨n, rfl⟩ | ⟨A, rfl⟩
      · exact ⟨{PsiSpace.nat n}, ⟨isClopen_singleton_nat n, rfl⟩,
          Set.singleton_subset_iff.mpr (hWU hxW)⟩
      · let F : Set ℕ := {n : ℕ | n ∈ (A : Set ℕ) ∧ PsiSpace.nat n ∉ W}
        refine ⟨psiBasicNbhd A F,
          ⟨isClopen_psiBasicNbhd h𝒜 A (isOpen_psiSpace_iff.mp hWo A hxW),
            rem_mem_psiBasicNbhd A F⟩, fun z hz ↦ ?_⟩
        rcases PsiSpace.eq_nat_or_rem z with ⟨n, rfl⟩ | ⟨B, rfl⟩
        · have hn := mem_psiBasicNbhd_nat.mp hz
          by_contra hnot; exact hn.2 ⟨hn.1, fun hW ↦ hnot (hWU hW)⟩
        · rw [mem_psiBasicNbhd_rem.mp hz]; exact hWU hxW,
      fun ⟨_, ⟨hVc, hxV⟩, hVU⟩ ↦ Filter.mem_of_superset (hVc.isOpen.mem_nhds hxV) hVU⟩

/-- Every subset of the remainder $\mathcal{A} \subseteq \Psi(\mathcal{A})$ is closed. -/
theorem isClosed_image_rem (S : Set 𝒜) : IsClosed (PsiSpace.rem '' S) := by
  rw [← isOpen_compl_iff, isOpen_psiSpace_iff]; intro A _
  refine Set.finite_empty.subset fun n ⟨_, hn⟩ ↦ ?_
  simp only [Set.mem_compl_iff, not_not, Set.mem_image] at hn
  obtain ⟨B, _, hB⟩ := hn; exact PsiSpace.rem_ne_nat B n hB

/-- For a MAD family $\mathcal{A}$, `PsiSpace 𝒜` is feebly compact. -/
theorem feeblyCompactSpace_psiSpace (h𝒜 : IsMaximalAlmostDisjointFamily 𝒜) :
    FeeblyCompactSpace (PsiSpace 𝒜) := by
  classical
  refine ⟨fun U hUo hUlf ↦ ?_⟩
  by_contra hinf
  let I : Set ℕ := {k : ℕ | (U k).Nonempty}
  have hex : ∀ k : I, ∃ n : ℕ, PsiSpace.nat n ∈ U k.val := fun ⟨k, x, hx⟩ ↦ by
    rcases PsiSpace.eq_nat_or_rem x with ⟨n, rfl⟩ | ⟨A, rfl⟩
    · exact ⟨n, hx⟩
    · obtain ⟨n, hnA, hnot⟩ := ((h𝒜.isAlmostDisjointFamily.infinite_of_mem A.property).sdiff
        (isOpen_psiSpace_iff.mp (hUo k) A hx)).nonempty
      exact ⟨n, by by_contra hnu; exact hnot ⟨hnA, hnu⟩⟩
  choose x hx using hex
  have hrange_inf : (Set.range x).Infinite := fun hfin ↦ by
    have hfiber : ∀ n : ℕ, (x ⁻¹' {n}).Finite := fun n ↦ by
      obtain ⟨t, ht, htf⟩ := hUlf (PsiSpace.nat n)
      exact (htf.preimage Subtype.val_injective.injOn).subset fun k hk ↦
        ⟨PsiSpace.nat n, by simpa [Set.mem_preimage, Set.mem_singleton_iff.mp hk] using hx k,
          mem_of_mem_nhds ht⟩
    have hI_fin : (Set.univ : Set I).Finite :=
      (hfin.biUnion fun n _ ↦ hfiber n).subset fun k _ ↦
        Set.mem_biUnion (Set.mem_range_self k) rfl
    exact hinf ((hI_fin.image Subtype.val).subset fun k hk ↦ ⟨⟨k, hk⟩, trivial, rfl⟩)
  obtain ⟨A, hA𝒜, hAinf⟩ := h𝒜.exists_infinite_inter hrange_inf
  obtain ⟨t, ht, hKfin⟩ := hUlf (PsiSpace.rem ⟨A, hA𝒜⟩)
  obtain ⟨O, hOt, hOo, hAO⟩ := mem_nhds_iff.mp ht
  have hF := isOpen_psiSpace_iff.mp hOo ⟨A, hA𝒜⟩ hAO
  have hsub : (Set.range x ∩ A) \ {n : ℕ | n ∈ A ∧ PsiSpace.nat n ∉ O} ⊆
      x '' {k : I | (U k.val ∩ t).Nonempty} := by
    rintro n ⟨⟨⟨k, rfl⟩, hnA⟩, hnotF⟩
    exact ⟨k, ⟨PsiSpace.nat (x k), hx k, hOt (by by_contra hno; exact hnotF ⟨hnA, hno⟩)⟩, rfl⟩
  exact (hAinf.sdiff hF) (((hKfin.preimage Subtype.val_injective.injOn).image x).subset hsub)

/-- For a MAD family $\mathcal{A}$, `PsiSpace 𝒜` is pseudocompact. -/
theorem isPseudocompact_psiSpace (h𝒜 : IsMaximalAlmostDisjointFamily 𝒜) :
    TopologicalSpace.IsPseudocompact (PsiSpace 𝒜) :=
  @FeeblyCompactSpace.toIsPseudocompact (PsiSpace 𝒜) _ (feeblyCompactSpace_psiSpace h𝒜)

/-- For any infinite family $\mathcal{A}$ of subsets of $\mathbb{N}$, `PsiSpace 𝒜` is not countably
compact. -/
theorem not_countablyCompactSpace_psiSpace (h𝒜 : 𝒜.Infinite) :
    ¬ CountablyCompactSpace (PsiSpace 𝒜) := fun hcc ↦ by
  let e : ℕ ↪ 𝒜 := h𝒜.natEmbedding
  have hS : IsCountablyCompact (PsiSpace.rem '' Set.range e) :=
    (isClosed_image_rem (Set.range e)).isCountablyCompact
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (U := fun n ↦ psiBasicNbhd (e n) ∅)
    (fun n ↦ isOpen_psiBasicNbhd (e n) Set.finite_empty)
    (by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact Set.mem_iUnion.mpr ⟨n, rem_mem_psiBasicNbhd (e n) ∅⟩)
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset t
  obtain ⟨n, hnt, hn⟩ := Set.mem_iUnion₂.mp (ht ⟨e m, ⟨m, rfl⟩, rfl⟩)
  exact hm ((e.injective (mem_psiBasicNbhd_rem.mp hn)) ▸ hnt)

end MrowkaIsbellSpace

section Witnesses

/-- Positive witness for `Topology.IsAlmostDisjointFamily` on `Set (Set ℕ)`. -/
theorem exists_isAlmostDisjointFamily :
    ∃ 𝒜 : Set (Set ℕ), 𝒜.Infinite ∧ IsAlmostDisjointFamily 𝒜 :=
  ⟨treeBranchFamily, infinite_treeBranchFamily, isAlmostDisjointFamily_treeBranchFamily⟩

/-- Negative witness for `Topology.IsAlmostDisjointFamily` on `Set (Set ℕ)`. -/
theorem exists_not_isAlmostDisjointFamily : ∃ 𝒜 : Set (Set ℕ), ¬ IsAlmostDisjointFamily 𝒜 := by
  refine ⟨{Set.univ, Set.Ici (1 : ℕ)}, fun h ↦ ?_⟩
  have hne : (Set.univ : Set ℕ) ≠ Set.Ici 1 := fun heq ↦ by
    have h0 : (0 : ℕ) ∈ Set.Ici (1 : ℕ) := heq ▸ Set.mem_univ 0; simp at h0
  have hfin := h.finite_inter (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) hne
  rw [Set.univ_inter] at hfin
  exact Set.infinite_of_injective_forall_mem Nat.succ_injective (fun n ↦ Nat.succ_pos n) hfin

/-- Positive witness for `Topology.IsMaximalAlmostDisjointFamily` on `Set (Set ℕ)`. -/
theorem exists_isMaximalAlmostDisjointFamily :
    ∃ 𝒜 : Set (Set ℕ), IsMaximalAlmostDisjointFamily 𝒜 :=
  ⟨continuumMadFamily, isMaximalAlmostDisjointFamily_continuumMadFamily⟩

/-- Sharpness witness: there exists an infinite almost disjoint family on $\mathbb{N}$ that is not
maximal almost disjoint. -/
theorem exists_infinite_isAlmostDisjointFamily_not_maximal :
    ∃ 𝒜 : Set (Set ℕ),
      IsAlmostDisjointFamily 𝒜 ∧ 𝒜.Infinite ∧ ¬ IsMaximalAlmostDisjointFamily 𝒜 := by
  let col : ℕ → Set ℕ := fun k ↦ Set.range (Nat.pair k)
  have hcol_inf : ∀ k, (col k).Infinite := fun k ↦ Set.infinite_range_of_injective fun _ _ h ↦ by
    simpa [Nat.unpair_pair] using congr_arg (fun p ↦ (Nat.unpair p).2) h
  have hcol_disj : ∀ k₁ k₂, k₁ ≠ k₂ → col k₁ ∩ col k₂ = ∅ := fun k₁ k₂ hne ↦ by
    ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and, col,
      Set.mem_range]
    rintro ⟨_, rfl⟩ ⟨_, hm⟩
    have h1 := congr_arg (fun p ↦ (Nat.unpair p).1) hm; simp only [Nat.unpair_pair] at h1
    exact hne h1.symm
  have hinj : Injective (fun k : ℕ ↦ col (k + 1)) := fun k₁ k₂ h ↦ by
    by_contra hne
    have h0 : Nat.pair (k₁ + 1) 0 ∈ col (k₁ + 1) ∩ col (k₂ + 1) :=
      ⟨⟨0, rfl⟩, by change col (k₁ + 1) = col (k₂ + 1) at h; exact h ▸ ⟨0, rfl⟩⟩
    rw [hcol_disj (k₁ + 1) (k₂ + 1) (by omega)] at h0; exact h0
  refine ⟨Set.range (fun k : ℕ ↦ col (k + 1)), ⟨?_, ?_⟩, Set.infinite_range_of_injective hinj, ?_⟩
  · rintro _ ⟨k, rfl⟩; exact hcol_inf (k + 1)
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
    rw [hcol_disj (k₁ + 1) (k₂ + 1) (fun h ↦ hne (congr_arg col h))]; exact Set.finite_empty
  · intro hmad
    obtain ⟨_, ⟨k, rfl⟩, hinf⟩ := hmad.exists_infinite_inter (hcol_inf 0)
    rw [hcol_disj 0 (k + 1) (Nat.zero_ne_add_one k)] at hinf; exact hinf Set.finite_empty

end Witnesses

end Topology

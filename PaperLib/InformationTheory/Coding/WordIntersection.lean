module

public import PaperLib.Combinatorics.SetFamily.Shifting
public import PaperLib.InformationTheory.Coding.Anticode
public import PaperLib.InformationTheory.Coding.PrescribedDistance
public import PaperLib.InformationTheory.Coding.WeightShell

/-!
# Word $t$-Intersection, Fixed-Core Slices, and Generalized Symbol Compression

This module develops foundational combinatorial machinery for nonzero agreement intersection
(`(t, k)_q`-intersecting families) and generalized symbol compression on finite Hamming spaces
`ι → α`:

1. **Nonzero agreement counts and word $t$-intersection**: defines
   `InformationTheory.nonzeroAgreeCount` (coordinates where two words share the same nonzero
   symbol) and `InformationTheory.IsWordTIntersecting`, proves Hamming-distance decompositions
   relating `hammingDist`, common support, and `nonzeroAgreeCount`, links word $t$-intersection to
   constant-weight anticodes of diameter `2 * (k - t)` and $t$-intersecting support families, and
   enumerates weight-`k` slices with fixed nonzero coordinates
   (`InformationTheory.card_filter_weightShell_fixed_and_nonzero`,
   `InformationTheory.card_filter_weightShell_fixed`).
2. **Generalized symbol compression (`InformationTheory.valueCompress`)**: proves exact cardinality
   preservation, sum evaluation over compressed images (`InformationTheory.sum_valueCompress`),
   witness extraction when compression acts nontrivially
   (`InformationTheory.exists_mem_of_valueCompress_ne`), weight-shell preservation (`b ≠ 0, a ≠ 0`),
   Hamming diameter non-increase (`IsAnticode`), and word $t$-intersection preservation
   (`IsWordTIntersecting`).
3. **Concrete `[Nontrivial]` witness**: certifies positive and negative word $t$-intersection and
   the induced constant-weight anticode bound on `Fin 4 → ZMod 3`, under standard Lean axioms.

## Main declarations

- `InformationTheory.nonzeroAgreeCount`, `InformationTheory.nonzeroAgreeCount_def`,
  `InformationTheory.nonzeroAgreeCount_comm`, `InformationTheory.nonzeroAgreeCount_self`,
  `InformationTheory.nonzeroAgreeCount_zero_left`,
  `InformationTheory.nonzeroAgreeCount_zero_right`,
  `InformationTheory.nonzeroAgreeCount_le_card_commonSupport`,
  `InformationTheory.nonzeroAgreeCount_le_hammingNorm_left`,
  `InformationTheory.nonzeroAgreeCount_le_hammingNorm_right`,
  `InformationTheory.nonzeroAgreeCount_hammingIsometry`,
  `InformationTheory.hammingDist_add_card_commonSupport_add_nonzeroAgreeCount`,
  `InformationTheory.hammingDist_add_two_mul_nonzeroAgreeCount_add`: nonzero agreement count API
  and Hamming weight decompositions.
- `InformationTheory.IsWordTIntersecting`, `InformationTheory.isWordTIntersecting_def`,
  `InformationTheory.isWordTIntersecting_iff`, `InformationTheory.isWordTIntersecting_empty`,
  `InformationTheory.isWordTIntersecting_singleton`, `InformationTheory.IsWordTIntersecting.mono`,
  `InformationTheory.IsWordTIntersecting.subset`,
  `InformationTheory.IsWordTIntersecting.image_hammingIsometry`,
  `InformationTheory.IsWordTIntersecting.isAnticode`,
  `InformationTheory.IsWordTIntersecting.t_inter_supports`,
  `InformationTheory.hammingNorm_eq_card_add_compl`,
  `InformationTheory.card_filter_fun_weight_subset`,
  `InformationTheory.card_filter_weightShell_fixed_and_nonzero`,
  `InformationTheory.card_filter_weightShell_fixed`: word $t$-intersection predicate and slice
  counts.
- `InformationTheory.valueCompress`, `InformationTheory.valueCompress_def`,
  `InformationTheory.valueCompress_self`, `InformationTheory.card_valueCompress`,
  `InformationTheory.sum_valueCompress`, `InformationTheory.exists_mem_of_valueCompress_ne`,
  `InformationTheory.subset_weightShell_valueCompress`,
  `InformationTheory.isAnticode_valueCompress`,
  `InformationTheory.isWordTIntersecting_valueCompress`: generalized symbol compression.
- `InformationTheory.wordTIntersecting_basic_witness_fin_four_zmod_three`: nontrivial concrete
  witness.

## References

* Xuan Wang, Tuvi Etzion, Denis Krotov, Minjia Shi, *Maximum Size $t$-Intersecting Families and
  Anticodes*, arXiv:2503.15116 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Function TauCeti

namespace InformationTheory

/-! ### 1. Nonzero agreement counts and word $t$-intersection -/

section NonzeroAgreement

variable {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]

/-- The number of coordinates at which `x` and `y` take the same nonzero value. -/
def nonzeroAgreeCount (x y : ι → α) : ℕ :=
  (Finset.univ.filter fun i : ι ↦ x i = y i ∧ x i ≠ 0).card

/-- Definitional expansion of `InformationTheory.nonzeroAgreeCount`. -/
theorem nonzeroAgreeCount_def (x y : ι → α) :
    nonzeroAgreeCount x y = (Finset.univ.filter fun i : ι ↦ x i = y i ∧ x i ≠ 0).card := by rfl

/-- Symmetry of `InformationTheory.nonzeroAgreeCount`. -/
theorem nonzeroAgreeCount_comm (x y : ι → α) :
    nonzeroAgreeCount x y = nonzeroAgreeCount y x := by
  rw [nonzeroAgreeCount_def, nonzeroAgreeCount_def]
  congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2⟩⟩

/-- `nonzeroAgreeCount x x` equals `hammingNorm x`. -/
@[simp] theorem nonzeroAgreeCount_self (x : ι → α) :
    nonzeroAgreeCount x x = hammingNorm x := by
  rw [nonzeroAgreeCount_def, hammingNorm]; congr 1; ext i; simp

/-- `nonzeroAgreeCount 0 y = 0`. -/
@[simp] theorem nonzeroAgreeCount_zero_left (y : ι → α) :
    nonzeroAgreeCount (0 : ι → α) y = 0 := by
  simp [nonzeroAgreeCount_def]

/-- `nonzeroAgreeCount x 0 = 0`. -/
@[simp] theorem nonzeroAgreeCount_zero_right (x : ι → α) :
    nonzeroAgreeCount x (0 : ι → α) = 0 := by
  rw [nonzeroAgreeCount_comm]; exact nonzeroAgreeCount_zero_left x

/-- `nonzeroAgreeCount x y` is bounded by the size of the common nonzero support of `x` and `y`. -/
theorem nonzeroAgreeCount_le_card_commonSupport (x y : ι → α) :
    nonzeroAgreeCount x y ≤ (Finset.univ.filter fun i : ι ↦ x i ≠ 0 ∧ y i ≠ 0).card := by
  refine card_le_card fun i hi ↦ ?_
  rw [mem_filter] at hi ⊢
  exact ⟨mem_univ i, hi.2.2, hi.2.1 ▸ hi.2.2⟩

/-- `nonzeroAgreeCount x y` is bounded by `hammingNorm x`. -/
theorem nonzeroAgreeCount_le_hammingNorm_left (x y : ι → α) :
    nonzeroAgreeCount x y ≤ hammingNorm x := by
  refine card_le_card fun i hi ↦ ?_
  rw [mem_filter] at hi ⊢
  exact ⟨mem_univ i, hi.2.2⟩

/-- `nonzeroAgreeCount x y` is bounded by `hammingNorm y`. -/
theorem nonzeroAgreeCount_le_hammingNorm_right (x y : ι → α) :
    nonzeroAgreeCount x y ≤ hammingNorm y :=
  nonzeroAgreeCount_comm x y ▸ nonzeroAgreeCount_le_hammingNorm_left y x

/-- Invariance of `nonzeroAgreeCount` under zero-preserving Hamming isometries. -/
theorem nonzeroAgreeCount_hammingIsometry {κ β : Type*} [Fintype κ] [Zero β] [DecidableEq β]
    (e : κ ≃ ι) (σ : κ → α ≃ β) (hσ0 : ∀ j, σ j 0 = 0) (x y : ι → α) :
    nonzeroAgreeCount (hammingIsometry e σ x) (hammingIsometry e σ y) = nonzeroAgreeCount x y := by
  rw [nonzeroAgreeCount_def, nonzeroAgreeCount_def]
  refine Finset.card_nbij (fun j ↦ e j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun i hi ↦ ?_)
  · rw [mem_coe, mem_filter] at hj ⊢
    refine ⟨mem_univ _, (σ j).injective hj.2.1, fun h0 ↦ hj.2.2 ?_⟩
    rw [hammingIsometry_apply, h0, hσ0 j]
  · rw [mem_coe, mem_filter] at hi
    refine ⟨e.symm i, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩), e.apply_symm_apply i⟩
    · simp [hammingIsometry_apply, hi.2.1]
    · simp only [hammingIsometry_apply, Equiv.apply_symm_apply]
      intro h0
      exact hi.2.2 ((σ (e.symm i)).injective (h0.trans (hσ0 (e.symm i)).symm))

private lemma coord_weight_identities (a b : α) :
    ((if a ≠ b then 1 else 0) + (if a ≠ 0 ∧ b ≠ 0 then 1 else 0) +
        (if a = b ∧ a ≠ 0 then 1 else 0) =
        (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0)) ∧
    ((if a ≠ b then 1 else 0) + 2 * (if a = b ∧ a ≠ 0 then 1 else 0) +
        (if a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b then 1 else 0) =
        (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0)) := by
  rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
  · simp
  · simp [hb, Ne.symm hb]
  · simp [ha]
  · rcases eq_or_ne a b with rfl | hxy
    · simp [ha]
    · simp [ha, hb, hxy]

/-- Fundamental weight identity decomposing `hammingNorm x + hammingNorm y` into
`hammingDist x y`, the size of the common support `{i | x i ≠ 0 ∧ y i ≠ 0}`, and
`nonzeroAgreeCount x y`. -/
theorem hammingDist_add_card_commonSupport_add_nonzeroAgreeCount (x y : ι → α) :
    hammingDist x y + (Finset.univ.filter fun i : ι ↦ x i ≠ 0 ∧ y i ≠ 0).card +
        nonzeroAgreeCount x y =
      hammingNorm x + hammingNorm y := by
  rw [hammingDist, nonzeroAgreeCount_def, hammingNorm, hammingNorm]
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (coord_weight_identities (x i) (y i)).1

/-- Decomposition of `hammingNorm x + hammingNorm y` into `hammingDist x y`, twice the number of
nonzero agreements, and the number of coordinates where both words are nonzero and distinct. -/
theorem hammingDist_add_two_mul_nonzeroAgreeCount_add (x y : ι → α) :
    hammingDist x y + 2 * nonzeroAgreeCount x y +
        (Finset.univ.filter fun i : ι ↦ x i ≠ 0 ∧ y i ≠ 0 ∧ x i ≠ y i).card =
      hammingNorm x + hammingNorm y := by
  rw [hammingDist, nonzeroAgreeCount_def, hammingNorm, hammingNorm]
  simp only [Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (coord_weight_identities (x i) (y i)).2

/-- A finite code `F : Finset (ι → α)` is word `t`-intersecting (`(t, k)_q`-intersecting when
supported on weight `k`) if every two words in `F` agree on at least `t` nonzero coordinates. -/
def IsWordTIntersecting (F : Finset (ι → α)) (t : ℕ) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, t ≤ nonzeroAgreeCount x y

/-- Definitional expansion of `InformationTheory.IsWordTIntersecting`. -/
theorem isWordTIntersecting_def (F : Finset (ι → α)) (t : ℕ) :
    IsWordTIntersecting F t = (∀ x ∈ F, ∀ y ∈ F, t ≤ nonzeroAgreeCount x y) := by rfl

/-- Membership characterization of `InformationTheory.IsWordTIntersecting`. -/
@[simp, grind =] theorem isWordTIntersecting_iff {F : Finset (ι → α)} {t : ℕ} :
    IsWordTIntersecting F t ↔ ∀ x ∈ F, ∀ y ∈ F, t ≤ nonzeroAgreeCount x y := by rfl

/-- The empty code is vacuously word `t`-intersecting for every `t`. -/
theorem isWordTIntersecting_empty (t : ℕ) :
    IsWordTIntersecting (∅ : Finset (ι → α)) t := by
  simp [isWordTIntersecting_iff]

/-- Every singleton word `{x}` is word `(hammingNorm x)`-intersecting. -/
theorem isWordTIntersecting_singleton (x : ι → α) :
    IsWordTIntersecting ({x} : Finset (ι → α)) (hammingNorm x) := by
  simp [isWordTIntersecting_iff]

/-- Monotonicity of `IsWordTIntersecting` downward in the intersection parameter `t`. -/
theorem IsWordTIntersecting.mono {F : Finset (ι → α)} {t₁ t₂ : ℕ}
    (hF : IsWordTIntersecting F t₁) (ht : t₂ ≤ t₁) : IsWordTIntersecting F t₂ :=
  fun x hx y hy ↦ ht.trans (hF x hx y hy)

/-- Hereditary property of `IsWordTIntersecting` under subsets. -/
theorem IsWordTIntersecting.subset {F₁ F₂ : Finset (ι → α)} {t : ℕ}
    (hF : IsWordTIntersecting F₂ t) (hsub : F₁ ⊆ F₂) : IsWordTIntersecting F₁ t :=
  fun x hx y hy ↦ hF x (hsub hx) y (hsub hy)

/-- Transport of `IsWordTIntersecting` along a zero-preserving Hamming isometry. -/
theorem IsWordTIntersecting.image_hammingIsometry {κ β : Type*} [Fintype κ] [Zero β] [DecidableEq β]
    {F : Finset (ι → α)} {t : ℕ} (hF : IsWordTIntersecting F t) (e : κ ≃ ι) (σ : κ → α ≃ β)
    (hσ0 : ∀ j, σ j 0 = 0) :
    IsWordTIntersecting (F.image (hammingIsometry e σ)) t := by
  intro u hu v hv
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  rw [nonzeroAgreeCount_hammingIsometry e σ hσ0 x y]
  exact hF x hx y hy

/-- Every word `t`-intersecting code in `weightShell ι α k` is a `2 * (k - t)`-anticode. -/
theorem IsWordTIntersecting.isAnticode [Fintype α] {F : Finset (ι → α)} {k t : ℕ}
    (hFk : F ⊆ weightShell ι α k) (hFt : IsWordTIntersecting F t) :
    IsAnticode F (2 * (k - t)) := by
  rw [isAnticode_iff]
  intro x hx y hy
  have hwx := (mem_weightShell _ _).mp (hFk hx)
  have hwy := (mem_weightShell _ _).mp (hFk hy)
  have hdec := hammingDist_add_card_commonSupport_add_nonzeroAgreeCount x y
  have hagree : t ≤ nonzeroAgreeCount x y := hFt x hx y hy
  have hle := nonzeroAgreeCount_le_card_commonSupport x y
  omega

/-- Supports of words in a word `t`-intersecting family form a `t`-intersecting set family. -/
theorem IsWordTIntersecting.t_inter_supports [DecidableEq ι]
    {F : Finset (ι → α)} {t : ℕ} (hFt : IsWordTIntersecting F t) :
    ((F.image fun x ↦ Finset.univ.filter fun i : ι ↦ x i ≠ 0 : Finset (Finset ι)) :
      Set (Finset ι)).IsTIntersecting t := by
  intro A hA B hB
  obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp hA)
  obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_coe.mp hB)
  have hinter : (Finset.univ.filter fun i : ι ↦ x i ≠ 0 ∧ y i ≠ 0) =
      (Finset.univ.filter fun i : ι ↦ x i ≠ 0) ∩
        (Finset.univ.filter fun i : ι ↦ y i ≠ 0) := by
    ext i; simp
  rw [← hinter]
  exact (hFt x hx y hy).trans (nonzeroAgreeCount_le_card_commonSupport x y)

/-- Decomposition of `hammingNorm x` as `#S` plus the number of nonzero coordinates off `S`,
when `x` is nonzero on `S`. -/
lemma hammingNorm_eq_card_add_compl [DecidableEq ι] {x : ι → α} {S : Finset ι}
    (hxS : ∀ i ∈ S, x i ≠ 0) :
    hammingNorm x = #S + (Finset.univ.filter fun r : {i : ι // i ∉ S} ↦ x r.val ≠ 0).card := by
  have hpart : (Finset.univ.filter fun i : ι ↦ x i ≠ 0) =
      S ∪ (Finset.univ.filter fun i : ι ↦ i ∉ S ∧ x i ≠ 0) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_union]
    exact ⟨fun h ↦ by by_cases hi : i ∈ S <;> simp_all,
      fun h ↦ h.elim (hxS i) fun h' ↦ h'.2⟩
  have hd : Disjoint S (Finset.univ.filter fun i : ι ↦ i ∉ S ∧ x i ≠ 0) :=
    Finset.disjoint_left.mpr fun _ hi h ↦ (mem_filter.mp h).2.1 hi
  have hsub : (Finset.univ.filter fun i : ι ↦ i ∉ S ∧ x i ≠ 0).card =
      (Finset.univ.filter fun r : {i : ι // i ∉ S} ↦ x r.val ≠ 0).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i, (mem_filter.mp hi).2.1⟩) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun r hr ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.2
    · simp only [mem_filter, mem_univ, true_and] at hr ⊢
      exact ⟨r.val, ⟨r.property, hr⟩, rfl⟩
  rw [hammingNorm, hpart, card_union_of_disjoint hd, hsub]

private lemma fun_heq_of_set_eq {R β : Type*} {S T : Finset R} (hST : S = T)
    {f : S → β} {g : T → β} (hfg : ∀ r (hS : r ∈ S) (hT : r ∈ T), f ⟨r, hS⟩ = g ⟨r, hT⟩) :
    HEq f g := by
  subst hST
  exact heq_of_eq (funext fun r ↦ hfg r.val r.property r.property)

/-- Exact enumeration of functions `f : R → β` of weight `m` taking nonzero values inside `E`. -/
theorem card_filter_fun_weight_subset {R β : Type*} [Fintype R] [DecidableEq R]
    [Fintype β] [Zero β] [DecidableEq β] (E : Finset β) (hE0 : (0 : β) ∉ E) (m : ℕ) :
    #((Finset.univ : Finset (R → β)).filter fun f ↦
        (Finset.univ.filter fun r : R ↦ f r ≠ 0).card = m ∧ ∀ r, f r ≠ 0 → f r ∈ E) =
      (Fintype.card R).choose m * (#E) ^ m := by
  let dom := ((Finset.univ : Finset R).powersetCard m).sigma fun S : Finset R ↦
    Fintype.piFinset fun _ : S ↦ E
  have hbij :
      #((Finset.univ : Finset (R → β)).filter fun f ↦
          (Finset.univ.filter fun r : R ↦ f r ≠ 0).card = m ∧ ∀ r, f r ≠ 0 → f r ∈ E) =
        #dom := by
    refine Finset.card_bij'
      (fun f _ ↦ ⟨Finset.univ.filter fun r : R ↦ f r ≠ 0, fun r ↦ f r.val⟩)
      (fun p _ r ↦ if hr : r ∈ p.1 then p.2 ⟨r, hr⟩ else 0) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [mem_filter, mem_univ, true_and] at hf
      simp only [dom, mem_sigma, mem_powersetCard, subset_univ, true_and, Fintype.mem_piFinset]
      exact ⟨hf.1, fun r ↦ hf.2 r.val (mem_filter.mp r.property).2⟩
    · intro p hp
      simp only [dom, mem_sigma, mem_powersetCard, subset_univ, true_and,
        Fintype.mem_piFinset] at hp
      simp only [mem_filter, mem_univ, true_and]
      let f : R → β := fun r ↦ if hr : r ∈ p.1 then p.2 ⟨r, hr⟩ else 0
      have hsupp : (Finset.univ.filter fun r : R ↦ f r ≠ 0) = p.1 := by
        ext r; simp only [f, mem_filter, mem_univ, true_and]
        refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
        · by_contra hnot; simp [hnot] at hr
        · simp only [dite_eq_left_of_eq_true (eq_true hr)]
          exact fun h0 ↦ hE0 (h0 ▸ hp.2 ⟨r, hr⟩)
      refine ⟨by rw [hsupp, hp.1], fun r hr ↦ ?_⟩
      have hrp : r ∈ p.1 := by rw [← hsupp]; exact mem_filter.mpr ⟨mem_univ _, hr⟩
      simpa [f, hrp] using hp.2 ⟨r, hrp⟩
    · intro f _; ext r
      by_cases hr : f r ≠ 0
      · simp [hr]
      · simp [not_not.mp hr]
    · intro ⟨S, g⟩ hp
      simp only [dom, mem_sigma, mem_powersetCard, subset_univ, true_and,
        Fintype.mem_piFinset] at hp
      have hsupp : (Finset.univ.filter fun r : R ↦
          (if hr : r ∈ S then g ⟨r, hr⟩ else (0 : β)) ≠ 0) = S := by
        ext r; simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
        · by_contra hnot; simp [hnot] at hr
        · simp only [dite_eq_left_of_eq_true (eq_true hr)]
          exact fun h0 ↦ hE0 (h0 ▸ hp.2 ⟨r, hr⟩)
      exact Sigma.ext hsupp (fun_heq_of_set_eq hsupp fun r _ h₂ ↦ by simp [h₂])
  rw [hbij, card_sigma]
  have hterm : ∀ S ∈ (Finset.univ : Finset R).powersetCard m,
      #(Fintype.piFinset fun _ : S ↦ E) = (#E) ^ m := fun S hS ↦ by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe,
      (mem_powersetCard.mp hS).2]
  rw [sum_congr rfl hterm, sum_const, smul_eq_mul, card_powersetCard, card_univ]

/-- Exact enumeration of words of weight `k` having fixed nonzero entries `c` on `T` and arbitrary
nonzero entries on `M` (disjoint from `T`):
`(Fintype.card ι - #T - #M).choose (k - #T - #M) * (Fintype.card α - 1) ^ (k - #T)` whenever
`#T + #M ≤ k`. -/
theorem card_filter_weightShell_fixed_and_nonzero [Fintype α] [DecidableEq ι]
    {T M : Finset ι} (hTM : Disjoint T M) (c : ι → α) (hc : ∀ i ∈ T, c i ≠ 0)
    {k : ℕ} (hk : #T + #M ≤ k) :
    #((weightShell ι α k).filter fun x ↦ (∀ i ∈ T, x i = c i) ∧ (∀ i ∈ M, x i ≠ 0)) =
      (Fintype.card ι - #T - #M).choose (k - #T - #M) *
        (Fintype.card α - 1) ^ (k - #T) := by
  let R := {i : ι // i ∉ T ∪ M}
  let E : Finset α := Finset.univ.erase 0
  let NZM : Finset (M → α) := Fintype.piFinset fun _ : M ↦ E
  let WR : Finset (R → α) := (Finset.univ : Finset (R → α)).filter fun f ↦
    (Finset.univ.filter fun r : R ↦ f r ≠ 0).card = k - #T - #M ∧ ∀ r, f r ≠ 0 → f r ∈ E
  have hbij :
      #((weightShell ι α k).filter fun x ↦ (∀ i ∈ T, x i = c i) ∧ (∀ i ∈ M, x i ≠ 0)) =
        #(NZM ×ˢ WR) := by
    refine Finset.card_bij'
      (fun x _ ↦ (fun i : M ↦ x i.val, fun i : R ↦ x i.val))
      (fun p _ i ↦ if hiT : i ∈ T then c i else if hiM : i ∈ M then p.1 ⟨i, hiM⟩ else
        p.2 ⟨i, fun h ↦ (mem_union.mp h).elim hiT hiM⟩)
      ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_filter, mem_weightShell] at hx
      rcases hx with ⟨hxnorm, hxT, hxM⟩
      rw [mem_product, Fintype.mem_piFinset, mem_filter]
      have hxTM : ∀ i ∈ T ∪ M, x i ≠ 0 := fun i hi ↦ (mem_union.mp hi).elim
        (fun hT ↦ hxT i hT ▸ hc i hT) (fun hM ↦ hxM i hM)
      have hwt := hammingNorm_eq_card_add_compl hxTM
      rw [card_union_of_disjoint hTM, hxnorm] at hwt
      have hr_card : (Finset.univ.filter fun r : R ↦ x r.val ≠ 0).card = k - #T - #M := by
        dsimp only [R] at *; omega
      exact ⟨fun i ↦ mem_erase.mpr ⟨hxM i.val i.property, mem_univ _⟩, mem_univ _, hr_card,
        fun r hr ↦ mem_erase.mpr ⟨hr, mem_univ _⟩⟩
    · intro p hp
      rw [mem_product, Fintype.mem_piFinset, mem_filter] at hp
      rw [mem_filter, mem_weightShell]
      let f : ι → α := fun i ↦ if hiT : i ∈ T then c i else if hiM : i ∈ M then p.1 ⟨i, hiM⟩
        else p.2 ⟨i, fun h ↦ (mem_union.mp h).elim hiT hiM⟩
      have hfT : ∀ i ∈ T, f i = c i := fun i hi ↦ by simp [f, hi]
      have hfM : ∀ i ∈ M, f i ≠ 0 := fun i hi ↦ by
        have hnot : i ∉ T := Finset.disjoint_right.mp hTM hi
        simpa [f, hnot, hi] using (mem_erase.mp (hp.1 ⟨i, hi⟩)).1
      have hfTM : ∀ i ∈ T ∪ M, f i ≠ 0 := fun i hi ↦
        (mem_union.mp hi).elim (fun hT ↦ hfT i hT ▸ hc i hT) (hfM i)
      have hwt := hammingNorm_eq_card_add_compl hfTM
      have hsub : (Finset.univ.filter fun r : R ↦ f r.val ≠ 0).card =
          (Finset.univ.filter fun r : R ↦ p.2 r ≠ 0).card := by
        congr 1; ext r
        have hnT : r.val ∉ T := fun h ↦ r.property (mem_union_left M h)
        have hnM : r.val ∉ M := fun h ↦ r.property (mem_union_right T h)
        simp [f, hnT, hnM]
      rw [card_union_of_disjoint hTM, hsub, hp.2.2.1] at hwt
      exact ⟨by change hammingNorm f = k; omega, hfT, hfM⟩
    · intro x hx
      rw [mem_filter] at hx
      ext i
      by_cases hiT : i ∈ T
      · simp [hiT, hx.2.1 i hiT]
      · by_cases hiM : i ∈ M <;> simp [hiT, hiM]
    · intro p _
      ext1 <;> funext i
      · simp [Finset.disjoint_right.mp hTM i.property, i.property]
      · have hnT : i.val ∉ T := fun h ↦ i.property (mem_union_left M h)
        have hnM : i.val ∉ M := fun h ↦ i.property (mem_union_right T h)
        simp [hnT, hnM]
  have hcardR : Fintype.card R = Fintype.card ι - #T - #M := by
    have hRcompl : Fintype.card R = (T ∪ M)ᶜ.card := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
    rw [hRcompl, card_compl, card_union_of_disjoint hTM]; omega
  have hE0 : (0 : α) ∉ E := notMem_erase 0 _
  have hEcard : #E = Fintype.card α - 1 := by simp [E]
  have hWR : #WR = (Fintype.card ι - #T - #M).choose (k - #T - #M) *
      (Fintype.card α - 1) ^ (k - #T - #M) := by
    simpa [WR, hcardR, hEcard] using card_filter_fun_weight_subset (R := R) E hE0 (k - #T - #M)
  have hNZM : #NZM = (Fintype.card α - 1) ^ #M := by
    simp [NZM, Fintype.card_piFinset, hEcard]
  rw [hbij, card_product, hNZM, hWR, mul_left_comm, ← pow_add,
    show #M + (k - #T - #M) = k - #T by omega, mul_comm]

/-- Exact enumeration of words of weight `k` having fixed nonzero entries `c` on `T`:
`(Fintype.card ι - #T).choose (k - #T) * (Fintype.card α - 1) ^ (k - #T)` whenever `#T ≤ k`. -/
theorem card_filter_weightShell_fixed [Fintype α] [DecidableEq ι]
    (T : Finset ι) (c : ι → α) (hc : ∀ i ∈ T, c i ≠ 0) {k : ℕ} (hk : #T ≤ k) :
    #((weightShell ι α k).filter fun x ↦ ∀ i ∈ T, x i = c i) =
      (Fintype.card ι - #T).choose (k - #T) * (Fintype.card α - 1) ^ (k - #T) := by
  have hcongr :
      (weightShell ι α k).filter (fun x ↦ ∀ i ∈ T, x i = c i) =
        (weightShell ι α k).filter fun x ↦
          (∀ i ∈ T, x i = c i) ∧ (∀ i ∈ (∅ : Finset ι), x i ≠ 0) :=
    Finset.filter_congr fun _ _ ↦ by simp
  rw [hcongr]
  simpa using card_filter_weightShell_fixed_and_nonzero
    (disjoint_empty_right T) c hc (by simpa using hk)

end NonzeroAgreement

/-! ### 2. Generalized symbol compression (`valueCompress`) -/

section ValueCompress

/-- One-coordinate symbol compression `valueCompress i b a F`: replaces `x i = b` with `a`
whenever `Function.update x i a ∉ F`. -/
def valueCompress {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (i : ι) (b a : α) (F : Finset (ι → α)) : Finset (ι → α) :=
  F.image fun x ↦
    if x i = b ∧ Function.update x i a ∉ F then Function.update x i a else x

/-- Definitional expansion of `InformationTheory.valueCompress`. -/
theorem valueCompress_def {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (i : ι) (b a : α) (F : Finset (ι → α)) :
    valueCompress i b a F =
      F.image fun x ↦
        if x i = b ∧ Function.update x i a ∉ F then Function.update x i a else x := by rfl

@[simp] theorem valueCompress_self {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (i : ι) (a : α) (F : Finset (ι → α)) :
    valueCompress i a a F = F := by
  ext x
  simp only [valueCompress_def, mem_image]
  refine ⟨?_, fun hx ↦ ⟨x, hx, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    split_ifs with h
    · rwa [Function.update_eq_self_iff.mpr h.1.symm]
    · exact hy
  · split_ifs with h
    · exact Function.update_eq_self_iff.mpr h.1.symm
    · rfl

private lemma injOn_compressStep {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (i : ι) (b a : α) (F : Finset (ι → α)) :
    Set.InjOn
      (fun x : ι → α ↦ if x i = b ∧ Function.update x i a ∉ F then Function.update x i a else x)
      (F : Set (ι → α)) := by
  intro x hx y hy hxy
  dsimp only at hxy
  by_cases h₁ : x i = b ∧ Function.update x i a ∉ F
  · by_cases h₂ : y i = b ∧ Function.update y i a ∉ F
    · simp only [eq_true h₁, eq_true h₂, ↓reduceIte] at hxy
      have hxj : ∀ j ≠ i, x j = y j := fun j hj ↦ by
        have := congrFun hxy j; simpa [Function.update_of_ne hj] using this
      ext j; by_cases hj : j = i
      · subst hj; exact h₁.1.trans h₂.1.symm
      · exact hxj j hj
    · simp only [eq_true h₁, eq_false h₂, ↓reduceIte] at hxy
      exact absurd (hxy ▸ hy) h₁.2
  · by_cases h₂ : y i = b ∧ Function.update y i a ∉ F
    · simp only [eq_false h₁, eq_true h₂, ↓reduceIte] at hxy
      exact absurd (hxy.symm ▸ hx) h₂.2
    · simp only [eq_false h₁, eq_false h₂, ↓reduceIte] at hxy
      exact hxy

/-- `valueCompress i b a` always preserves code cardinality. -/
@[simp] theorem card_valueCompress {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (i : ι) (b a : α) (F : Finset (ι → α)) :
    #(valueCompress i b a F) = #F := by
  rw [valueCompress_def]
  exact card_image_of_injOn (injOn_compressStep i b a F)

/-- Evaluation of sums over `valueCompress i b a F` via the injective compression step on `F`. -/
theorem sum_valueCompress {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (i : ι) (b a : α) (F : Finset (ι → α)) (φ : (ι → α) → ℕ) :
    ∑ x ∈ valueCompress i b a F, φ x =
      ∑ x ∈ F,
        φ (if x i = b ∧ Function.update x i a ∉ F then Function.update x i a else x) := by
  rw [valueCompress_def]
  exact Finset.sum_image (injOn_compressStep i b a F)

/-- If `valueCompress i b a F ≠ F`, then some `x₀ ∈ F` moves to `Function.update x₀ i a ∉ F`. -/
theorem exists_mem_of_valueCompress_ne {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {i : ι} {b a : α} {F : Finset (ι → α)} (hne : valueCompress i b a F ≠ F) :
    ∃ x₀ ∈ F, x₀ i = b ∧ Function.update x₀ i a ∉ F := by
  by_contra hnot
  push Not at hnot
  have hsub : valueCompress i b a F ⊆ F := fun y hy ↦ by
    rw [valueCompress_def, mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    split_ifs with h
    · exact absurd (hnot x hx h.1) h.2
    · exact hx
  exact hne (eq_of_subset_of_card_le hsub (card_valueCompress i b a F).ge)

/-- Replacing a nonzero symbol `b` by another nonzero symbol `a` preserves `weightShell ι α k`. -/
theorem subset_weightShell_valueCompress {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Zero α] [DecidableEq α] {i : ι} {b a : α} (hb : b ≠ 0) (ha : a ≠ 0)
    {F : Finset (ι → α)} {k : ℕ} (hF : F ⊆ weightShell ι α k) :
    valueCompress i b a F ⊆ weightShell ι α k := by
  intro y hy
  rw [valueCompress_def, mem_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  split_ifs with h
  · rw [mem_weightShell]
    have hnorm := (mem_weightShell _ _).mp (hF hx)
    have hsupp : (Finset.univ.filter fun j : ι ↦ Function.update x i a j ≠ 0) =
        Finset.univ.filter fun j : ι ↦ x j ≠ 0 := by
      ext j; simp only [mem_filter, mem_univ, true_and]
      by_cases hj : j = i
      · subst hj; simp [ha, h.1, hb]
      · simp [Function.update_of_ne hj]
    rwa [hammingNorm, hsupp, ← hammingNorm]
  · exact hF hx

private lemma hammingDist_compress_left {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {i : ι} {b a : α} {F : Finset (ι → α)} {d : ℕ} (hF : IsAnticode F d)
    {x y : ι → α} (hx : x ∈ F) (hy : y ∈ F)
    (hx_cond : x i = b ∧ Function.update x i a ∉ F)
    (hy_cond : ¬ (y i = b ∧ Function.update y i a ∉ F)) :
    hammingDist (Function.update x i a) y ≤ d := by
  have hFd := isAnticode_iff.mp hF
  by_cases hya : y i = a
  · have hsub : (Finset.univ.filter fun j : ι ↦ Function.update x i a j ≠ y j) ⊆
        Finset.univ.filter fun j : ι ↦ x j ≠ y j := fun j hj ↦ by
      rw [mem_filter] at hj ⊢
      by_cases hji : j = i
      · exfalso; exact hj.2 (by simp [hji, hya])
      · simpa [Function.update_of_ne hji] using hj
    exact (card_le_card hsub).trans (hFd x hx y hy)
  · by_cases hyb : y i = b
    · have hy' : Function.update y i a ∈ F := by
        by_contra hnot; exact hy_cond ⟨hyb, hnot⟩
      have hcross : hammingDist (Function.update x i a) y =
          hammingDist x (Function.update y i a) := by
        rw [hammingDist, hammingDist]; congr 1; ext j
        simp only [mem_filter, mem_univ, true_and]
        by_cases hj : j = i
        · subst hj; simp [hx_cond.1, hyb, eq_comm]
        · simp [hj]
      rw [hcross]; exact hFd x hx _ hy'
    · have hsame : hammingDist (Function.update x i a) y = hammingDist x y := by
        rw [hammingDist, hammingDist]; congr 1; ext j
        simp only [mem_filter, mem_univ, true_and]
        by_cases hj : j = i
        · subst hj; simp [hx_cond.1, Ne.symm hyb, Ne.symm hya]
        · simp [hj]
      rw [hsame]; exact hFd x hx y hy

/-- `valueCompress` never increases Hamming diameter (`IsAnticode`). -/
theorem isAnticode_valueCompress {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (i : ι) (b a : α) {F : Finset (ι → α)} {d : ℕ} (hF : IsAnticode F d) :
    IsAnticode (valueCompress i b a F) d := by
  rcases eq_or_ne b a with rfl | _
  · simpa [valueCompress_self] using hF
  · rw [isAnticode_iff]
    have hFd := isAnticode_iff.mp hF
    intro u hu v hv
    rw [valueCompress_def, mem_image] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    by_cases h₁ : x i = b ∧ Function.update x i a ∉ F
    · by_cases h₂ : y i = b ∧ Function.update y i a ∉ F
      · simp only [eq_true h₁, eq_true h₂, ↓reduceIte]
        have hboth : hammingDist (Function.update x i a) (Function.update y i a) =
            hammingDist x y := by
          rw [hammingDist, hammingDist]; congr 1; ext j
          simp only [mem_filter, mem_univ, true_and]
          by_cases hj : j = i
          · subst hj; simp [h₁.1, h₂.1]
          · simp [hj]
        rw [hboth]; exact hFd x hx y hy
      · simp only [eq_true h₁, eq_false h₂, ↓reduceIte]
        exact hammingDist_compress_left hF hx hy h₁ h₂
    · by_cases h₂ : y i = b ∧ Function.update y i a ∉ F
      · simp only [eq_false h₁, eq_true h₂, ↓reduceIte]
        rw [hammingDist_comm]
        exact hammingDist_compress_left hF hy hx h₂ h₁
      · simp only [eq_false h₁, eq_false h₂, ↓reduceIte]
        exact hFd x hx y hy

private lemma nonzeroAgreeCount_compress_left {ι α : Type*} [Fintype ι] [DecidableEq ι] [Zero α]
    [DecidableEq α] {i : ι} {b a : α} (hba : b ≠ a)
    {F : Finset (ι → α)} {t : ℕ} (hF : IsWordTIntersecting F t) {x y : ι → α}
    (hx : x ∈ F) (hy : y ∈ F) (hx_cond : x i = b ∧ Function.update x i a ∉ F)
    (hy_cond : ¬ (y i = b ∧ Function.update y i a ∉ F)) :
    t ≤ nonzeroAgreeCount (Function.update x i a) y := by
  by_cases hya : y i = a
  · have hsub : (Finset.univ.filter fun j : ι ↦ x j = y j ∧ x j ≠ 0) ⊆
        Finset.univ.filter fun j : ι ↦
          Function.update x i a j = y j ∧ Function.update x i a j ≠ 0 := fun j hj ↦ by
      rw [mem_filter] at hj ⊢
      by_cases hji : j = i
      · subst hji; exact absurd (hx_cond.1.symm.trans (hj.2.1.trans hya)) hba
      · simpa [Function.update_of_ne hji] using hj
    exact (hF x hx y hy).trans (card_le_card hsub)
  · by_cases hyb : y i = b
    · have hy' : Function.update y i a ∈ F := by
        by_contra hnot; exact hy_cond ⟨hyb, hnot⟩
      have heq : nonzeroAgreeCount (Function.update x i a) y =
          nonzeroAgreeCount x (Function.update y i a) := by
        rw [nonzeroAgreeCount_def, nonzeroAgreeCount_def]; congr 1; ext j
        simp only [mem_filter, mem_univ, true_and]
        by_cases hji : j = i
        · subst hji; simp [hx_cond.1, hyb, hba, hba.symm]
        · simp [hji]
      rw [heq]; exact hF x hx _ hy'
    · have heq : nonzeroAgreeCount (Function.update x i a) y = nonzeroAgreeCount x y := by
        rw [nonzeroAgreeCount_def, nonzeroAgreeCount_def]; congr 1; ext j
        simp only [mem_filter, mem_univ, true_and]
        by_cases hji : j = i
        · subst hji; simp [hx_cond.1, Ne.symm hyb, Ne.symm hya]
        · simp [hji]
      rw [heq]; exact hF x hx y hy

/-- `valueCompress i b a` with nonzero symbols `b ≠ 0, a ≠ 0` preserves
`IsWordTIntersecting F t`. -/
theorem isWordTIntersecting_valueCompress {ι α : Type*} [Fintype ι] [DecidableEq ι] [Zero α]
    [DecidableEq α] (i : ι) {b a : α} (hb : b ≠ 0) (ha : a ≠ 0)
    {F : Finset (ι → α)} {t : ℕ} (hF : IsWordTIntersecting F t) :
    IsWordTIntersecting (valueCompress i b a F) t := by
  rcases eq_or_ne b a with rfl | hba
  · simpa [valueCompress_self] using hF
  · intro u hu v hv
    rw [valueCompress_def, mem_image] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    by_cases h₁ : x i = b ∧ Function.update x i a ∉ F
    · by_cases h₂ : y i = b ∧ Function.update y i a ∉ F
      · simp only [eq_true h₁, eq_true h₂, ↓reduceIte]
        have hboth : nonzeroAgreeCount (Function.update x i a) (Function.update y i a) =
            nonzeroAgreeCount x y := by
          rw [nonzeroAgreeCount_def, nonzeroAgreeCount_def]; congr 1; ext j
          simp only [mem_filter, mem_univ, true_and]
          by_cases hj : j = i
          · subst hj; simp [h₁.1, h₂.1, ha, hb]
          · simp [hj]
        rw [hboth]; exact hF x hx y hy
      · simp only [eq_true h₁, eq_false h₂, ↓reduceIte]
        exact nonzeroAgreeCount_compress_left hba hF hx hy h₁ h₂
    · by_cases h₂ : y i = b ∧ Function.update y i a ∉ F
      · simp only [eq_false h₁, eq_true h₂, ↓reduceIte]
        rw [nonzeroAgreeCount_comm]
        exact nonzeroAgreeCount_compress_left hba hF hy hx h₂ h₁
      · simp only [eq_false h₁, eq_false h₂, ↓reduceIte]
        exact hF x hx y hy

end ValueCompress

/-! ### 3. Concrete `[Nontrivial]` witness -/

section Witnesses

/-- Concrete `[Nontrivial]` positive, negative, and induced constant-weight anticode witness for
`IsWordTIntersecting` on `Fin 4 → ZMod 3`. -/
theorem wordTIntersecting_basic_witness_fin_four_zmod_three :
    let F : Finset (Fin 4 → ZMod 3) := {![1, 1, 1, 0], ![1, 1, 2, 0]}
    Nontrivial (Fin 4 → ZMod 3) ∧
      F ⊆ weightShell (Fin 4) (ZMod 3) 3 ∧
      IsWordTIntersecting F 2 ∧ IsAnticode F (2 * (3 - 2)) ∧
      ¬ IsWordTIntersecting ({![1, 1, 1, 0], ![1, 2, 2, 0]} : Finset (Fin 4 → ZMod 3)) 2 := by
  dsimp only
  let F : Finset (Fin 4 → ZMod 3) := {![1, 1, 1, 0], ![1, 1, 2, 0]}
  have hF3 : F ⊆ weightShell (Fin 4) (ZMod 3) 3 := fun x hx ↦ by
    rw [mem_weightShell, hammingNorm]
    rcases mem_insert.mp hx with rfl | hx'
    · decide
    · rw [mem_singleton.mp hx']; decide
  have hFt : IsWordTIntersecting F 2 := fun x hx y hy ↦ by
    rw [nonzeroAgreeCount_def]
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · decide
    · rw [mem_singleton.mp hy']; decide
    · rw [mem_singleton.mp hx']; decide
    · rw [mem_singleton.mp hx', mem_singleton.mp hy']; decide
  refine ⟨inferInstance, hF3, hFt, hFt.isAnticode hF3, fun h ↦ ?_⟩
  have hlt := h ![1, 1, 1, 0] (by simp) ![1, 2, 2, 0] (by simp)
  rw [nonzeroAgreeCount_def] at hlt
  revert hlt; decide

end Witnesses

end InformationTheory

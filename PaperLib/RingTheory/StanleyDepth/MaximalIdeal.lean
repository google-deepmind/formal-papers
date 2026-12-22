module

public import PaperLib.RingTheory.StanleyDepth.IntervalPartition

/-!
# Boolean Interval Partitions and Stanley Depth of the Homogeneous Maximal Ideal

Biró–Howard–Keller–Trotter–Young Boolean interval partition theorem for
$\mathcal{P}(\sigma) \setminus \{\emptyset\}$, transport and specialization of
`MvPolynomial.IsIntervalPartition` / `MvPolynomial.finsetExp` to nonzero exponents, quadratic
pigeonhole upper bound, and the exact evaluation
$\mathrm{sdepth}(\mathfrak{m}) = \lceil |\sigma| / 2 \rceil$ on the homogeneous maximal ideal
$\mathfrak{m} = (x_i : i \in \sigma) \subseteq K[x_i : i \in \sigma]$.

## Main declarations

- `MvPolynomial.IsIntervalPartition.map_equiv`,
  `MvPolynomial.IsIntervalPartition.isExponentConePartition_ne_zero`: transport of
  `MvPolynomial.IsIntervalPartition` along bijections and conversion from interval partitions of
  nonempty subsets to exponent-cone partitions of nonzero exponents using `MvPolynomial.finsetExp`.
- `MvPolynomial.exists_isIntervalPartition_nonempty_ge_half_card`:
  Biró–Howard–Keller–Trotter–Young theorem constructing an `IsIntervalPartition` of
  `{S : Finset σ | S.Nonempty}` with `(Fintype.card σ + 1) / 2 ≤ (v i).card` for every `i`.
- `MvPolynomial.IsExponentConePartition.decompStanleyDepth_le_half_card_of_ne_zero`,
  `MvPolynomial.IsIntervalPartition.card_le_half_card_of_nonempty`,
  `MvPolynomial.stanleyDepth_coordVarIdeal_univ_le_half_card`,
  `MvPolynomial.stanleyDepth_coordVarIdeal_univ_le`,
  `MvPolynomial.stanleyDepth_coordVarIdeal_univ_eq`,
  `MvPolynomial.le_stanleyDepth_coordVarIdeal_univ_three_split`,
  `MvPolynomial.two_le_stanleyDepth_coordVarIdeal_univ_of_three_le`,
  `MvPolynomial.stanleyDepth_coordVarIdeal_univ_le_prod_self`: quadratic pigeonhole upper bound,
  optimality, exact evaluation $\mathrm{sdepth}(\mathfrak{m}) = \lceil |\sigma| / 2 \rceil$,
  three-block cyclic and threshold lower bounds, and comparison
  $\mathrm{sdepth}(\mathfrak{m}) \le \mathrm{sdepth}(S \oplus \mathfrak{m})$.
- `MvPolynomial.exists_isIntervalPartition_fin_three_nonempty_and_not`,
  `MvPolynomial.stanleyDepth_coordVarIdeal_univ_fin_three_rat`,
  `MvPolynomial.stanleyDepth_coordVarIdeal_univ_fin_four_rat`,
  `MvPolynomial.stanleyDepth_coordVarIdeal_univ_fin_nine`,
  `MvPolynomial.stanleyDepth_coordVarIdeal_univ_empty_rat`: concrete `Fin 3`, `Fin 4`, `Fin 9`,
  and `Empty` benchmark witnesses.

## References

- C. Biró, D. M. Howard, M. T. Keller, W. T. Trotter, and S. J. Young, *Interval partitions and
  Stanley depth*, J. Combin. Theory Ser. A **117** (2010), 475–482.
- J. Herzog, *A Survey on Stanley Depth*, in *Monomial Ideals, Computations and Applications*,
  Lecture Notes in Math. **2083**, Springer (2013), 3–45.
- J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics **260**, Springer (2010).
- D. Popescu, *Stanley depth of multigraded modules*, J. Algebra **321** (2009), 2782–2797.
* Adrian Popescu, *An algorithm to compute the Hilbert depth*, arXiv:1307.6084 (2013) (source
  licensed under CC-PDDC).
-/

public section

open DirectSum

/-! ### 1. Transport and nonzero exponent-cone bridge for `IsIntervalPartition` -/

namespace MvPolynomial

section IntervalPartitionHelpers

variable {σ : Type*}

/-- Transporting a Boolean interval partition `IsIntervalPartition` along `e : σ ≃ τ`. -/
theorem IsIntervalPartition.map_equiv {τ : Type*} (e : σ ≃ τ) {P : Set (Finset σ)} {r : ℕ}
    {u v : Fin r → Finset σ} (hP : IsIntervalPartition P u v) :
    IsIntervalPartition ((Finset.map e.toEmbedding) '' P)
      (fun i ↦ (u i).map e.toEmbedding) (fun i ↦ (v i).map e.toEmbedding) := by
  have hmem_iff : ∀ (i : Fin r) (T : Finset τ),
      ((u i).map e.toEmbedding ⊆ T ∧ T ⊆ (v i).map e.toEmbedding) ↔
        (u i ⊆ T.map e.symm.toEmbedding ∧ T.map e.symm.toEmbedding ⊆ v i) := by
    intro i T
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩⟩
    · have hy : e x ∈ T := h1 (Finset.mem_map_of_mem e.toEmbedding hx)
      simpa using Finset.mem_map_of_mem e.symm.toEmbedding hy
    · obtain ⟨y, hyT, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨z, hzB, hze⟩ := Finset.mem_map.mp (h2 hyT)
      have hzy : z = e.symm y := e.injective (by simpa using hze)
      exact hzy ▸ hzB
    · obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨y, hyT, hye⟩ := Finset.mem_map.mp (h1 hxA)
      have hyx : y = e x := e.symm.injective (by simpa using hye)
      exact hyx ▸ hyT
    · have hx : e.symm y ∈ v i := h2 (Finset.mem_map_of_mem e.symm.toEmbedding hy)
      simpa using Finset.mem_map_of_mem e.toEmbedding hx
  rw [isIntervalPartition_iff] at hP ⊢
  refine ⟨fun i ↦ ⟨Finset.map_subset_map.mpr (hP.1 i).1, fun T h1 h2 ↦ ?_⟩, fun T hT ↦ ?_⟩
  · refine ⟨T.map e.symm.toEmbedding, ?_, ?_⟩
    · have hsub := (hmem_iff i T).mp ⟨h1, h2⟩
      exact (hP.1 i).2 _ hsub.1 hsub.2
    · ext y
      simp
  · rcases hT with ⟨S, hSP, rfl⟩
    have hmap_symm : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
      ext x
      simp
    obtain ⟨i, hi, huniq⟩ := hP.2 S hSP
    refine ⟨i, (hmem_iff i _).mpr (hmap_symm.symm ▸ hi), fun j hj ↦ huniq j ?_⟩
    exact hmap_symm ▸ (hmem_iff j _).mp hj

/-- Any `IsIntervalPartition` of `{S : Finset σ | S.Nonempty}` induces an exponent-cone partition
of `{γ : σ →₀ ℕ | γ ≠ 0}` with cone apices `finsetExp (u i)`. -/
theorem IsIntervalPartition.isExponentConePartition_ne_zero {r : ℕ} {u v : Fin r → Finset σ}
    (hP : IsIntervalPartition {S : Finset σ | S.Nonempty} u v) :
    IsExponentConePartition {γ : σ →₀ ℕ | γ ≠ 0} (fun i ↦ finsetExp (u i)) v := by
  obtain ⟨huv, huniq⟩ := isIntervalPartition_iff.mp hP
  rw [isExponentConePartition_iff]
  refine ⟨fun i γ hcone ↦ ?_, fun γ hγ ↦ ?_⟩
  · have hsupp := (memExponentCone_finsetExp_iff (huv i).1).mp hcone
    exact Finsupp.support_nonempty_iff.mp ((huv i).2 γ.support hsupp.1 hsupp.2)
  · obtain ⟨i, hi, hi_uniq⟩ := huniq γ.support (Finsupp.support_nonempty_iff.mpr hγ)
    refine ⟨i, (memExponentCone_finsetExp_iff (huv i).1).mpr hi, fun j hj ↦ hi_uniq j ?_⟩
    exact (memExponentCone_finsetExp_iff (huv j).1).mp hj

end IntervalPartitionHelpers

/-! ### 2. Biró–Howard–Keller–Trotter–Young Boolean interval partition theorem -/

section BiroPartition

private instance instNeZeroTwoMulAddOne (k : ℕ) : NeZero (2 * k + 1) :=
  ⟨by omega⟩

private def IsCyclicIndep (k : ℕ) (C : Finset (ZMod (2 * k + 1))) : Prop :=
  ∀ x ∈ C, x + 1 ∉ C

private instance instDecidablePredIsCyclicIndep (k : ℕ) : DecidablePred (IsCyclicIndep k) :=
  fun C ↦ inferInstanceAs (Decidable (∀ x ∈ C, x + 1 ∉ C))

private def starSet {k : ℕ} (C : Finset (ZMod (2 * k + 1))) : Finset (ZMod (2 * k + 1)) :=
  C.image (fun x ↦ x - 1)

private lemma mem_starSet_iff {k : ℕ} {C : Finset (ZMod (2 * k + 1))}
    {x : ZMod (2 * k + 1)} :
    x ∈ starSet C ↔ x + 1 ∈ C := by
  simp only [starSet, Finset.mem_image]
  refine ⟨?_, fun hx ↦ ⟨x + 1, hx, by ring⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa using hy

private lemma disjoint_starSet {k : ℕ} {C : Finset (ZMod (2 * k + 1))}
    (hC : IsCyclicIndep k C) :
    Disjoint C (starSet C) :=
  Finset.disjoint_left.mpr fun x hxC hxS ↦ hC x hxC (mem_starSet_iff.mp hxS)

private lemma card_starSet {k : ℕ} (C : Finset (ZMod (2 * k + 1))) :
    (starSet C).card = C.card :=
  Finset.card_image_of_injective C fun x y hxy ↦ by
    have := congrArg (· + 1) hxy
    simpa using this

private def oddBot {k : ℕ} (C : Finset (ZMod (2 * k + 1))) : Finset (ZMod (2 * k + 1)) :=
  Finset.univ \ (C ∪ starSet C)

private def oddTop {k : ℕ} (C : Finset (ZMod (2 * k + 1))) : Finset (ZMod (2 * k + 1)) :=
  Finset.univ \ C

private lemma oddBot_subset_oddTop {k : ℕ} (C : Finset (ZMod (2 * k + 1))) :
    oddBot C ⊆ oddTop C :=
  Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_left

private lemma card_oddBot_add_two_mul_card {k : ℕ} {C : Finset (ZMod (2 * k + 1))}
    (hC : IsCyclicIndep k C) :
    (oddBot C).card + 2 * C.card = 2 * k + 1 := by
  have hunion : (C ∪ starSet C).card = 2 * C.card := by
    rw [Finset.card_union_of_disjoint (disjoint_starSet hC), card_starSet, ← two_mul C.card]
  have hsdiff : (Finset.univ \ (C ∪ starSet C)).card + (C ∪ starSet C).card =
      (Finset.univ : Finset (ZMod (2 * k + 1))).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  rw [oddBot, ← hunion, hsdiff, Finset.card_univ, ZMod.card]

private lemma oddBot_nonempty {k : ℕ} {C : Finset (ZMod (2 * k + 1))}
    (hC : IsCyclicIndep k C) :
    (oddBot C).Nonempty := by
  have hcard := card_oddBot_add_two_mul_card hC
  exact Finset.card_pos.mp (by omega)

private lemma le_card_oddTop {k : ℕ} {C : Finset (ZMod (2 * k + 1))}
    (hC : IsCyclicIndep k C) :
    k + 1 ≤ (oddTop C).card := by
  have hbot := card_oddBot_add_two_mul_card hC
  have htop : (oddTop C).card + C.card = 2 * k + 1 := by
    rw [oddTop, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C), Finset.card_univ,
      ZMod.card]
  omega

private lemma interval_odd_iff {k : ℕ} {C : Finset (ZMod (2 * k + 1))}
    (hC : IsCyclicIndep k C) (S : Finset (ZMod (2 * k + 1))) :
    (oddBot C ⊆ S ∧ S ⊆ oddTop C) ↔
      ∀ x : ZMod (2 * k + 1), x ∈ C ↔ (x ∉ S ∧ x + 1 ∉ C) := by
  refine ⟨fun ⟨hAS, hSB⟩ x ↦ ⟨fun hxC ↦ ⟨fun hxS ↦ ?_, hC x hxC⟩, fun ⟨hxS, hx1⟩ ↦ ?_⟩,
    fun hiff ↦ ⟨fun x hxA ↦ ?_, fun x hxS ↦ ?_⟩⟩
  · exact (Finset.mem_sdiff.mp (hSB hxS)).2 hxC
  · by_contra hxC
    have hx_not_star : x ∉ starSet C := fun hs ↦ hx1 (mem_starSet_iff.mp hs)
    have hx_bot : x ∈ oddBot C := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ x, fun hu ↦ (Finset.mem_union.mp hu).elim hxC hx_not_star⟩
    exact hxS (hAS hx_bot)
  · obtain ⟨_, hx_not_u⟩ := Finset.mem_sdiff.mp hxA
    have hxC : x ∉ C := fun h ↦ hx_not_u (Finset.mem_union_left _ h)
    have hx1 : x + 1 ∉ C := fun h ↦ hx_not_u (Finset.mem_union_right _ (mem_starSet_iff.mpr h))
    by_contra hxS
    exact hxC ((hiff x).mpr ⟨hxS, hx1⟩)
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxC ↦ ((hiff x).mp hxC).1 hxS⟩

private lemma odd_interval_subset_of_both {k : ℕ} {C₁ C₂ S : Finset (ZMod (2 * k + 1))}
    (h₁ : ∀ x : ZMod (2 * k + 1), x ∈ C₁ ↔ (x ∉ S ∧ x + 1 ∉ C₁))
    (h₂ : ∀ x : ZMod (2 * k + 1), x ∈ C₂ ↔ (x ∉ S ∧ x + 1 ∉ C₂)) :
    C₁ ⊆ C₂ := by
  have step₁₂ : ∀ y : ZMod (2 * k + 1), y ∈ C₁ ∧ y ∉ C₂ → y + 1 ∈ C₂ ∧ y + 1 ∉ C₁ := by
    intro y ⟨hy1, hy2⟩
    obtain ⟨hyS, hy1_not1⟩ := (h₁ y).mp hy1
    refine ⟨?_, hy1_not1⟩
    by_contra hy1_not2
    exact hy2 ((h₂ y).mpr ⟨hyS, hy1_not2⟩)
  have step₂₁ : ∀ y : ZMod (2 * k + 1), y ∈ C₂ ∧ y ∉ C₁ → y + 1 ∈ C₁ ∧ y + 1 ∉ C₂ := by
    intro y ⟨hy2, hy1⟩
    obtain ⟨hyS, hy1_not2⟩ := (h₂ y).mp hy2
    refine ⟨?_, hy1_not2⟩
    by_contra hy1_not1
    exact hy1 ((h₁ y).mpr ⟨hyS, hy1_not1⟩)
  intro x₀ hx₀1
  by_contra hx₀2
  have heven : ∀ j : ℕ,
      x₀ + ((2 * j : ℕ) : ZMod (2 * k + 1)) ∈ C₁ ∧
        x₀ + ((2 * j : ℕ) : ZMod (2 * k + 1)) ∉ C₂ := by
    intro j
    induction j with
    | zero => simpa using ⟨hx₀1, hx₀2⟩
    | succ j ih =>
      have h1 := step₁₂ _ ih
      have h2 := step₂₁ _ h1
      have hcast : x₀ + ((2 * (j + 1) : ℕ) : ZMod (2 * k + 1)) =
          x₀ + ((2 * j : ℕ) : ZMod (2 * k + 1)) + 1 + 1 := by
        push_cast
        ring
      rwa [hcast]
  have hlast := step₁₂ _ (heven k)
  have hwrap : x₀ + ((2 * k : ℕ) : ZMod (2 * k + 1)) + 1 = x₀ := by
    have hself : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self (2 * k + 1)
    calc
      x₀ + ((2 * k : ℕ) : ZMod (2 * k + 1)) + 1
        = x₀ + ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) := by push_cast; ring
      _ = x₀ + 0 := by rw [hself]
      _ = x₀ := add_zero x₀
  rw [hwrap] at hlast
  exact hlast.2 hx₀1

private def biroRecBool {k : ℕ} (S : Finset (ZMod (2 * k + 1))) (s₀ : ZMod (2 * k + 1)) :
    ℕ → Bool
  | 0 => false
  | t + 1 => decide (s₀ - ((t + 1 : ℕ) : ZMod (2 * k + 1)) ∉ S) && !biroRecBool S s₀ t

private lemma exists_odd_cyclicIndep {k : ℕ} {S : Finset (ZMod (2 * k + 1))} (hS : S.Nonempty) :
    ∃ C : Finset (ZMod (2 * k + 1)),
      IsCyclicIndep k C ∧ oddBot C ⊆ S ∧ S ⊆ oddTop C := by
  obtain ⟨s₀, hs₀⟩ := hS
  let C : Finset (ZMod (2 * k + 1)) :=
    Finset.univ.filter fun x ↦ biroRecBool S s₀ (s₀ - x).val = true
  have hiff : ∀ x : ZMod (2 * k + 1), x ∈ C ↔ (x ∉ S ∧ x + 1 ∉ C) := by
    intro x
    let y : ZMod (2 * k + 1) := s₀ - x
    have hy_cast : ((y.val : ℕ) : ZMod (2 * k + 1)) = y := ZMod.natCast_zmod_val y
    have hy_lt : y.val < 2 * k + 1 := ZMod.val_lt y
    have hx_eq : x = s₀ - y := (sub_sub_cancel s₀ x).symm
    have hx1_sub : s₀ - (x + 1) = y - 1 := sub_add_eq_sub_sub s₀ x 1
    cases ht : y.val with
    | zero =>
      have hy0 : y = 0 := by simpa [ht] using hy_cast.symm
      have hxs₀ : x = s₀ := by rw [hx_eq, hy0, sub_zero]
      subst hxs₀
      simp [C, biroRecBool, hs₀]
    | succ t =>
      have ht_lt : t < 2 * k + 1 := by omega
      have hy_succ : y = ((t + 1 : ℕ) : ZMod (2 * k + 1)) := by simpa [ht] using hy_cast.symm
      have hy_sub : y - 1 = ((t : ℕ) : ZMod (2 * k + 1)) := by
        rw [hy_succ]
        push_cast
        ring
      have hval_prev : (s₀ - (x + 1)).val = t := by
        rw [hx1_sub, hy_sub]
        exact ZMod.val_natCast_of_lt ht_lt
      have hx_mem : x ∈ C ↔ biroRecBool S s₀ (t + 1) = true := by
        simp [C, y, ht]
      have hx1_not : x + 1 ∉ C ↔ (!biroRecBool S s₀ t) = true := by
        simp [C, hval_prev]
      rw [hx_mem, biroRecBool, Bool.and_eq_true, decide_eq_true_eq, ← hx1_not, ← hy_succ, ← hx_eq]
  have hC : IsCyclicIndep k C := fun x hxC ↦ ((hiff x).mp hxC).2
  exact ⟨C, hC, (interval_odd_iff hC S).mpr hiff⟩

private lemma exists_partition_zmod_odd (k : ℕ) :
    ∃ (r : ℕ) (u v : Fin r → Finset (ZMod (2 * k + 1))),
      IsIntervalPartition {S : Finset (ZMod (2 * k + 1)) | S.Nonempty} u v ∧
        ∀ i : Fin r, k + 1 ≤ (v i).card := by
  let I := {C : Finset (ZMod (2 * k + 1)) // IsCyclicIndep k C}
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i ↦ oddBot (e.symm i).val, fun i ↦ oddTop (e.symm i).val, ?_,
    fun i ↦ le_card_oddTop (e.symm i).property⟩
  rw [isIntervalPartition_iff]
  refine ⟨fun i ↦ ⟨oddBot_subset_oddTop _, fun S hAS _ ↦
    (oddBot_nonempty (e.symm i).property).mono hAS⟩, fun S hS ↦ ?_⟩
  obtain ⟨C, hC, hCS⟩ := exists_odd_cyclicIndep hS
  refine ⟨e ⟨C, hC⟩, ?_, fun j hj ↦ ?_⟩
  · simpa using hCS
  · have h1 := (interval_odd_iff (e.symm j).property S).mp hj
    have h2 := (interval_odd_iff hC S).mp hCS
    have heq : (e.symm j).val = C :=
      Finset.Subset.antisymm (odd_interval_subset_of_both h1 h2)
        (odd_interval_subset_of_both h2 h1)
    have hsub : e.symm j = ⟨C, hC⟩ := Subtype.ext heq
    exact e.symm.injective (by simpa using hsub)

private lemma exists_partition_restrict_option {τ : Type*} {m r' : ℕ}
    {u' v' : Fin r' → Finset (Option τ)}
    (hP' : IsIntervalPartition {S : Finset (Option τ) | S.Nonempty} u' v')
    (hcard' : ∀ j : Fin r', m + 1 ≤ (v' j).card) :
    ∃ (r : ℕ) (u v : Fin r → Finset τ),
      IsIntervalPartition {S : Finset τ | S.Nonempty} u v ∧
        ∀ i : Fin r, m ≤ (v i).card := by
  classical
  let pull : Finset (Option τ) → Finset τ :=
    fun T ↦ T.preimage Option.some (Option.some_injective τ).injOn
  let push : Finset τ → Finset (Option τ) :=
    fun S ↦ S.map ⟨Option.some, Option.some_injective τ⟩
  have hmem_pull_iff : ∀ {A₀ B₀ : Finset (Option τ)}, (none : Option τ) ∉ A₀ →
      ∀ S : Finset τ,
        (pull A₀ ⊆ S ∧ S ⊆ pull B₀) ↔ (A₀ ⊆ push S ∧ push S ⊆ B₀) := by
    intro A₀ B₀ hnone S
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · cases y with
      | none => exact absurd hy hnone
      | some x =>
        have hxS : x ∈ S := h1 (Finset.mem_preimage.mpr hy)
        exact Finset.mem_map_of_mem ⟨Option.some, Option.some_injective τ⟩ hxS
    · obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_preimage.mp (h2 hxS)
    · have hsome : (some x : Option τ) ∈ push S := h1 (Finset.mem_preimage.mp hx)
      simpa [push] using hsome
    · exact Finset.mem_preimage.mpr
        (h2 (Finset.mem_map_of_mem ⟨Option.some, Option.some_injective τ⟩ hx))
  let J := {j : Fin r' // (none : Option τ) ∉ u' j}
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  refine ⟨Fintype.card J, fun i ↦ pull (u' (eJ.symm i).val), fun i ↦ pull (v' (eJ.symm i).val),
    ?_, fun i ↦ ?_⟩
  · rw [isIntervalPartition_iff]
    refine ⟨fun i ↦ ⟨fun x hx ↦ Finset.mem_preimage.mpr ((hP'.1 _).1 (Finset.mem_preimage.mp hx)),
      fun S h1 _ ↦ ?_⟩, fun S hS ↦ ?_⟩
    · have hu'_ne : (u' (eJ.symm i).val).Nonempty := hP'.left_mem (eJ.symm i).val
      obtain ⟨y, hy⟩ := hu'_ne
      cases y with
      | none => exact absurd hy (eJ.symm i).property
      | some x => exact ⟨x, h1 (Finset.mem_preimage.mpr hy)⟩
    · have hpush_ne : (push S).Nonempty := hS.map
      obtain ⟨j, hj, hj_uniq⟩ := hP'.2 (push S) hpush_ne
      have hnone_not : (none : Option τ) ∉ u' j := by
        intro hnone
        have hmem_push := hj.1 hnone
        simp [push] at hmem_push
      refine ⟨eJ ⟨j, hnone_not⟩, ?_, fun i hi ↦ ?_⟩
      · simpa using (hmem_pull_iff hnone_not S).mpr hj
      · have hj' : (eJ.symm i).val = j :=
          hj_uniq (eJ.symm i).val ((hmem_pull_iff (eJ.symm i).property S).mp hi)
        have hsub : eJ.symm i = ⟨j, hnone_not⟩ := Subtype.ext hj'
        exact eJ.symm.injective (by simpa using hsub)
  · dsimp only
    have hsub : v' (eJ.symm i).val ⊆ insert none (push (pull (v' (eJ.symm i).val))) := by
      intro y hy
      cases y with
      | none => exact Finset.mem_insert_self none _
      | some x =>
        exact Finset.mem_insert_of_mem
          (Finset.mem_map_of_mem ⟨Option.some, Option.some_injective τ⟩
            (Finset.mem_preimage.mpr hy))
    have hle1 : (v' (eJ.symm i).val).card ≤
        (insert none (push (pull (v' (eJ.symm i).val)))).card := Finset.card_le_card hsub
    have hle2 : (insert none (push (pull (v' (eJ.symm i).val)))).card ≤
        (push (pull (v' (eJ.symm i).val))).card + 1 := Finset.card_insert_le none _
    have hmap_card : (push (pull (v' (eJ.symm i).val))).card =
        (pull (v' (eJ.symm i).val)).card := Finset.card_map _
    have hj_card := hcard' (eJ.symm i).val
    omega

private lemma exists_partition_nonempty_transport {σ₁ σ₂ : Type*} (e : σ₁ ≃ σ₂) {m r : ℕ}
    {u v : Fin r → Finset σ₁}
    (hP : IsIntervalPartition {S : Finset σ₁ | S.Nonempty} u v)
    (hcard : ∀ i : Fin r, m ≤ (v i).card) :
    ∃ (r : ℕ) (u' v' : Fin r → Finset σ₂),
      IsIntervalPartition {S : Finset σ₂ | S.Nonempty} u' v' ∧
        ∀ i : Fin r, m ≤ (v' i).card := by
  have himg : (Finset.map e.toEmbedding) '' {S : Finset σ₁ | S.Nonempty} =
      {T : Finset σ₂ | T.Nonempty} := by
    ext T
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, fun hT ↦ ⟨T.map e.symm.toEmbedding, hT.map, ?_⟩⟩
    · rintro ⟨S, hS, rfl⟩
      exact hS.map
    · ext y
      simp
  refine ⟨r, fun i ↦ (u i).map e.toEmbedding, fun i ↦ (v i).map e.toEmbedding, ?_, fun i ↦ ?_⟩
  · simpa only [himg] using hP.map_equiv e
  · simpa only [Finset.card_map] using hcard i

/-- **Biró–Howard–Keller–Trotter–Young interval partition theorem.** For any finite nonempty type
`σ`, the family `{S : Finset σ | S.Nonempty}` of nonempty subsets of `σ` admits a Boolean interval
partition `IsIntervalPartition` whose top sets all have cardinality at least
`(Fintype.card σ + 1) / 2 = ⌈|σ| / 2⌉`. -/
theorem exists_isIntervalPartition_nonempty_ge_half_card (σ : Type*) [Fintype σ]
    [Nonempty σ] :
    ∃ (r : ℕ) (u v : Fin r → Finset σ),
      IsIntervalPartition {S : Finset σ | S.Nonempty} u v ∧
        ∀ i : Fin r, (Fintype.card σ + 1) / 2 ≤ (v i).card := by
  have hpos : 0 < Fintype.card σ := Fintype.card_pos
  by_cases hmod : Fintype.card σ % 2 = 1
  · let k : ℕ := Fintype.card σ / 2
    have hcard_eq : Fintype.card (ZMod (2 * k + 1)) = Fintype.card σ := by
      rw [ZMod.card]
      omega
    have hhalf : (Fintype.card σ + 1) / 2 = k + 1 := by omega
    obtain ⟨r, u, v, hP, hcard⟩ := exists_partition_zmod_odd k
    rw [hhalf]
    exact exists_partition_nonempty_transport (Fintype.equivOfCardEq hcard_eq) hP hcard
  · let k : ℕ := Fintype.card σ / 2 - 1
    have hn_eq : Fintype.card σ = 2 * (k + 1) := by omega
    have hopt_card : Fintype.card (ZMod (2 * (k + 1) + 1)) =
        Fintype.card (Option (Fin (2 * (k + 1)))) := by
      rw [ZMod.card, Fintype.card_option, Fintype.card_fin]
    obtain ⟨r₁, u₁, v₁, hP₁, hcard₁⟩ := exists_partition_zmod_odd (k + 1)
    obtain ⟨r₂, u₂, v₂, hP₂, hcard₂⟩ := exists_partition_nonempty_transport
      (Fintype.equivOfCardEq hopt_card) hP₁ hcard₁
    obtain ⟨r₃, u₃, v₃, hP₃, hcard₃⟩ := exists_partition_restrict_option hP₂ hcard₂
    have hfin_card : Fintype.card (Fin (2 * (k + 1))) = Fintype.card σ := by
      rw [Fintype.card_fin, hn_eq]
    have hhalf : (Fintype.card σ + 1) / 2 = k + 1 := by omega
    rw [hhalf]
    exact exists_partition_nonempty_transport (Fintype.equivOfCardEq hfin_card) hP₃ hcard₃

end BiroPartition

/-! ### 3. Quadratic pigeonhole upper bound and exact Stanley depth of the maximal ideal -/

section MaximalIdealDepth

/-- **Quadratic pigeonhole upper bound on nonzero exponent-cone partitions.** For a finite nonempty
type `σ`, every exponent-cone partition `(α, Z)` of `{γ : σ →₀ ℕ | γ ≠ 0}` satisfies
`decompStanleyDepth Z ≤ ((Fintype.card σ + 1) / 2 : ℕ)`. -/
theorem IsExponentConePartition.decompStanleyDepth_le_half_card_of_ne_zero {σ : Type*}
    [Fintype σ] [Nonempty σ] {r : ℕ} {α : Fin r → (σ →₀ ℕ)} {Z : Fin r → Finset σ}
    (hP : IsExponentConePartition {γ : σ →₀ ℕ | γ ≠ 0} α Z) :
    decompStanleyDepth Z ≤ (((Fintype.card σ + 1) / 2 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty σ›
  have hx₀_ne : finsetExp ({x₀} : Finset σ) ≠ 0 := by
    rw [← Finsupp.support_nonempty_iff, support_finsetExp]
    exact Finset.singleton_nonempty x₀
  obtain ⟨i₀, _, _⟩ := hP.2 (finsetExp {x₀}) hx₀_ne
  have hle_i₀ : decompStanleyDepth Z ≤ ((Z i₀).card : ℕ∞) := by
    rw [decompStanleyDepth_def]
    exact iInf_le _ i₀
  cases hd : decompStanleyDepth Z with
  | top =>
    rw [hd] at hle_i₀
    exact absurd hle_i₀ (by simp)
  | coe e =>
    rw [Nat.cast_le]
    have he : ∀ i : Fin r, e ≤ (Z i).card := by
      intro i
      have hi := (le_decompStanleyDepth_iff.mp hd.symm.le) i
      exact Nat.cast_le.mp hi
    let n : ℕ := Fintype.card σ
    have hn_pos : 1 ≤ n := Fintype.card_pos
    by_cases he0 : e = 0
    · omega
    · by_cases hn1 : n = 1
      · have hcard0 : (Z i₀).card ≤ n := Finset.card_le_univ (Z i₀)
        have he0' := he i₀
        omega
      · have he_pos : 1 ≤ e := by omega
        have hn2 : 2 ≤ n := by omega
        have hsing_ne : ∀ x : σ, finsetExp ({x} : Finset σ) ≠ 0 := fun x ↦ by
          rw [← Finsupp.support_nonempty_iff, support_finsetExp]
          exact Finset.singleton_nonempty x
        choose idx hidx_mem hidx_uniq using fun x : σ ↦ hP.2 (finsetExp {x}) (hsing_ne x)
        have hα_eq : ∀ x : σ, α (idx x) = finsetExp {x} := by
          intro x
          have hle : α (idx x) ≤ finsetExp {x} := (memExponentCone_iff.mp (hidx_mem x)).1
          have hne : α (idx x) ≠ 0 := hP.alpha_mem (idx x)
          obtain ⟨z, hz⟩ := Finsupp.support_nonempty_iff.mpr hne
          have hz_pos : 1 ≤ α (idx x) z :=
            Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hz)
          have hzx : z = x := by
            by_contra hne_zx
            have hle_z := hle z
            rw [finsetExp_apply, ite_eq_right (Finset.notMem_singleton.mpr hne_zx)] at hle_z
            omega
          subst hzx
          ext w
          by_cases hwx : w = z
          · subst hwx
            have hle_z := hle w
            rw [finsetExp_apply, ite_eq_left (Finset.mem_singleton_self w)] at hle_z ⊢
            omega
          · have hle_w := hle w
            rw [finsetExp_apply, ite_eq_right (Finset.notMem_singleton.mpr hwx)] at hle_w ⊢
            omega
        have hpair_cone : ∀ (x : σ) (y : ↥(Z (idx x) \ {x})),
            MemExponentCone (α (idx x)) (Z (idx x)) (finsetExp {x, y.val}) := by
          intro x y
          obtain ⟨hyZ, _⟩ := Finset.mem_sdiff.mp y.property
          rw [hα_eq x, memExponentCone_iff, finsetExp_le_iff, support_finsetExp]
          refine ⟨fun w hw ↦ ?_, fun k hlt ↦ ?_⟩
          · rw [Finset.mem_coe, Finset.mem_singleton.mp hw]
            exact Finset.mem_insert_self x _
          · by_cases hkx : k = x
            · subst hkx
              rw [finsetExp_apply, ite_eq_left (Finset.mem_singleton_self k),
                finsetExp_apply, ite_eq_left (Finset.mem_insert_self k _)] at hlt
              exact absurd hlt (lt_irrefl _)
            · by_cases hky : k = y.val
              · exact hky ▸ hyZ
              · have hk_not : k ∉ ({x, y.val} : Finset σ) := by simp [hkx, hky]
                rw [finsetExp_apply, ite_eq_right (Finset.notMem_singleton.mpr hkx),
                  finsetExp_apply, ite_eq_right hk_not] at hlt
                exact absurd hlt (lt_irrefl _)
        let pairMap : (Σ x : σ, ↥(Z (idx x) \ {x})) → {T : Finset σ // T.card = 2} :=
          fun p ↦
            ⟨{p.1, p.2.val},
              Finset.card_pair
                (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp p.2.property).2).symm⟩
        have hpair_inj : Function.Injective pairMap := by
          rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp
          have hset : ({x₁, y₁.val} : Finset σ) = {x₂, y₂.val} := congrArg Subtype.val hp
          have hγ_ne : finsetExp ({x₁, y₁.val} : Finset σ) ≠ 0 := by
            rw [← Finsupp.support_nonempty_iff, support_finsetExp]
            exact ⟨x₁, Finset.mem_insert_self _ _⟩
          have hc₁ := hpair_cone x₁ y₁
          have hc₂ : MemExponentCone (α (idx x₂)) (Z (idx x₂))
              (finsetExp {x₁, y₁.val}) := hset.symm ▸ hpair_cone x₂ y₂
          obtain ⟨_, _, huniq⟩ := hP.2 (finsetExp {x₁, y₁.val}) hγ_ne
          have hidx_eq : idx x₁ = idx x₂ := (huniq _ hc₁).trans (huniq _ hc₂).symm
          have hα₁₂ : finsetExp ({x₁} : Finset σ) = finsetExp {x₂} := by
            rw [← hα_eq x₁, hidx_eq, hα_eq x₂]
          have hsupp : ({x₁} : Finset σ) = {x₂} := by
            simpa only [support_finsetExp] using congrArg Finsupp.support hα₁₂
          have hx_eq : x₁ = x₂ := Finset.singleton_injective hsupp
          subst hx_eq
          have hy₁_ne : y₁.val ≠ x₁ :=
              Finset.notMem_singleton.mp (Finset.mem_sdiff.mp y₁.property).2
          have hy₁_mem : y₁.val ∈ ({x₁, y₂.val} : Finset σ) := by
            rw [← hset]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hy_eq : y₁.val = y₂.val := by
            rcases Finset.mem_insert.mp hy₁_mem with h_eq | hmem
            · exact absurd h_eq hy₁_ne
            · exact Finset.mem_singleton.mp hmem
          exact congrArg (Sigma.mk x₁) (Subtype.ext hy_eq)
        let ePow : {T : Finset σ // T.card = 2} ≃
            ↥((Finset.univ : Finset σ).powersetCard 2) :=
          { toFun := fun T ↦ ⟨T.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.property⟩⟩
            invFun := fun T ↦ ⟨T.val, (Finset.mem_powersetCard.mp T.property).2⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        have hdom_le_cod :
            Fintype.card (Σ x : σ, ↥(Z (idx x) \ {x})) ≤ n.choose 2 := by
          calc
            Fintype.card (Σ x : σ, ↥(Z (idx x) \ {x}))
              ≤ Fintype.card {T : Finset σ // T.card = 2} :=
                Fintype.card_le_of_injective pairMap hpair_inj
            _ = Fintype.card ↥((Finset.univ : Finset σ).powersetCard 2) :=
                Fintype.card_congr ePow
            _ = ((Finset.univ : Finset σ).powersetCard 2).card := Fintype.card_coe _
            _ = n.choose 2 := by
                rw [Finset.card_powersetCard, Finset.card_univ]
        have hsdiff_ge : ∀ x : σ, e - 1 ≤ (Z (idx x) \ {x}).card := by
          intro x
          have hsub : Z (idx x) ⊆ (Z (idx x) \ {x}) ∪ {x} := by
            intro w hw
            by_cases hwx : w = x
            · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hwx)
            · exact Finset.mem_union_left _
                (Finset.mem_sdiff.mpr ⟨hw, Finset.notMem_singleton.mpr hwx⟩)
          have hle_u : (Z (idx x)).card ≤ ((Z (idx x) \ {x}) ∪ {x}).card :=
            Finset.card_le_card hsub
          have hle_add : ((Z (idx x) \ {x}) ∪ {x}).card ≤ (Z (idx x) \ {x}).card + 1 := by
            simpa using Finset.card_union_le (Z (idx x) \ {x}) {x}
          have hex := he (idx x)
          omega
        have hmul_le : n * (e - 1) ≤ Fintype.card (Σ x : σ, ↥(Z (idx x) \ {x})) := by
          rw [Fintype.card_sigma]
          calc
            n * (e - 1) = ∑ _x : σ, (e - 1) := by
              simp [n]
            _ ≤ ∑ x : σ, Fintype.card ↥(Z (idx x) \ {x}) :=
              Finset.sum_le_sum fun x _ ↦ by
                rw [Fintype.card_coe]
                exact hsdiff_ge x
        have hchoose : n * (e - 1) ≤ n * (n - 1) / 2 := by
          rw [← Nat.choose_two_right n]
          exact hmul_le.trans hdom_le_cod
        have hmul2 : n * (2 * (e - 1)) ≤ n * (n - 1) := by
          calc
            n * (2 * (e - 1)) = 2 * (n * (e - 1)) := by ring
            _ ≤ 2 * (n * (n - 1) / 2) := Nat.mul_le_mul_left 2 hchoose
            _ ≤ n * (n - 1) := Nat.mul_div_le (n * (n - 1)) 2
        have h2e : 2 * (e - 1) ≤ n - 1 := Nat.le_of_mul_le_mul_left hmul2 hn_pos
        omega

/-- Optimality of the Biró–Howard–Keller–Trotter–Young bound: in any Boolean interval partition of
`{S : Finset σ | S.Nonempty}` on a finite nonempty type `σ`, some top set `v i` has cardinality at
most `(Fintype.card σ + 1) / 2`. -/
theorem IsIntervalPartition.card_le_half_card_of_nonempty {σ : Type*}
    [Fintype σ] [Nonempty σ] {r : ℕ} {u v : Fin r → Finset σ}
    (hP : IsIntervalPartition {S : Finset σ | S.Nonempty} u v) :
    ∃ i : Fin r, (v i).card ≤ (Fintype.card σ + 1) / 2 := by
  obtain ⟨x₀⟩ := ‹Nonempty σ›
  obtain ⟨i₀, _, _⟩ := hP.2 {x₀} (Finset.singleton_nonempty x₀)
  have hle := hP.isExponentConePartition_ne_zero.decompStanleyDepth_le_half_card_of_ne_zero
  by_contra! hgt
  have hlt : (((Fintype.card σ + 1) / 2 : ℕ) : ℕ∞) < decompStanleyDepth v := by
    have hmin : (((Fintype.card σ + 1) / 2 + 1 : ℕ) : ℕ∞) ≤ decompStanleyDepth v :=
      le_decompStanleyDepth_iff.mpr fun i ↦ Nat.cast_le.mpr (hgt i)
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self _)) hmin
  exact not_lt_of_ge hle hlt

/-- Over a nontrivial commutative ring `R`, a monic monomial `monomial γ 1` lies in the homogeneous
maximal ideal `coordVarIdeal R Set.univ` if and only if `γ ≠ 0`. -/
theorem monomial_one_mem_coordVarIdeal_univ_iff {R σ : Type*} [CommRing R] [Nontrivial R]
    {γ : σ →₀ ℕ} :
    monomial γ (1 : R) ∈ coordVarIdeal R (Set.univ : Set σ) ↔ γ ≠ 0 := by
  classical
  rw [mem_coordVarIdeal_univ_iff_coeff_zero, coeff_monomial]
  split_ifs with h0
  · subst h0
    simp
  · exact ⟨fun _ ↦ Ne.symm h0, fun _ ↦ rfl⟩

/-- Upper bound $\mathrm{sdepth}(\mathfrak{m}) \le \lceil |\sigma| / 2 \rceil$ for the homogeneous
maximal ideal `coordVarIdeal K Set.univ` over a field `K` on a finite nonempty variable set `σ`. -/
theorem stanleyDepth_coordVarIdeal_univ_le_half_card {K σ : Type*} [Field K] [Fintype σ]
    [Nonempty σ] :
    stanleyDepth
      (submoduleMultigradedPiece (multigradedPiece K σ)
        (coordVarIdeal K (Set.univ : Set σ))) ≤
      (((Fintype.card σ + 1) / 2 : ℕ) : ℕ∞) := by
  refine stanleyDepth_ideal_le_of_conePartition (isMonomialIdeal_coordVarIdeal K Set.univ) ?_
  intro r α Z hP
  have hset :
      {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ coordVarIdeal K (Set.univ : Set σ)} =
        {γ : σ →₀ ℕ | γ ≠ 0} := by
    ext γ
    exact monomial_one_mem_coordVarIdeal_univ_iff
  rw [hset] at hP
  exact hP.decompStanleyDepth_le_half_card_of_ne_zero

/-- Upper bound `sdepth(m) ≤ ⌈|σ| / 2⌉ = (Nat.card σ + 1) / 2` for the homogeneous maximal ideal
`m = coordVarIdeal K Set.univ` on any nonempty finite variable type `σ`. -/
theorem stanleyDepth_coordVarIdeal_univ_le {K σ : Type*} [Field K] [Finite σ] [Nonempty σ] :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        (coordVarIdeal K (Set.univ : Set σ) : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) ≤
      ((Nat.card σ + 1) / 2 : ℕ) := by
  cases nonempty_fintype σ
  rw [Nat.card_eq_fintype_card]
  exact stanleyDepth_coordVarIdeal_univ_le_half_card

/-- **Stanley depth of the homogeneous maximal ideal.** Over a field `K` and a finite nonempty
variable set `σ`, the homogeneous maximal ideal `coordVarIdeal K Set.univ` has Stanley depth
`((Fintype.card σ + 1) / 2 : ℕ) = ⌈|σ| / 2⌉`. -/
theorem stanleyDepth_coordVarIdeal_univ_eq {K σ : Type*} [Field K] [Fintype σ] [Nonempty σ] :
    stanleyDepth
      (submoduleMultigradedPiece (multigradedPiece K σ)
        (coordVarIdeal K (Set.univ : Set σ))) =
      (((Fintype.card σ + 1) / 2 : ℕ) : ℕ∞) := by
  refine le_antisymm stanleyDepth_coordVarIdeal_univ_le_half_card ?_
  obtain ⟨r, u, v, hP, hcard⟩ := exists_isIntervalPartition_nonempty_ge_half_card σ
  have hset :
      {γ : σ →₀ ℕ | γ ≠ 0} =
        {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ coordVarIdeal K (Set.univ : Set σ)} := by
    ext γ
    exact monomial_one_mem_coordVarIdeal_univ_iff.symm
  have hcone : IsExponentConePartition
      {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ coordVarIdeal K (Set.univ : Set σ)}
      (fun i ↦ finsetExp (u i)) v :=
    hset ▸ hP.isExponentConePartition_ne_zero
  have hle_decomp : (((Fintype.card σ + 1) / 2 : ℕ) : ℕ∞) ≤ decompStanleyDepth v :=
    le_decompStanleyDepth_iff.mpr fun i ↦ Nat.cast_le.mpr (hcard i)
  exact hle_decomp.trans (hcone.le_stanleyDepth_ideal (isMonomialIdeal_coordVarIdeal K Set.univ))

/-- Three-block cyclic lower bound on `stanleyDepth` of `coordVarIdeal K Set.univ`: partitioning `σ`
into three nonempty blocks `S₀, S₁, S₂` yields
`min (sdepth m_{S₀} + |S₂|) (sdepth m_{S₁} + |S₀|) (sdepth m_{S₂} + |S₁|)
  (sdepth m_{S₀} + sdepth m_{S₁} + sdepth m_{S₂}) ≤ sdepth m_σ`. -/
theorem le_stanleyDepth_coordVarIdeal_univ_three_split {K σ : Type*} [Field K] [Finite σ]
    (S₀ S₁ S₂ : Set σ) (h₀₁ : Disjoint S₀ S₁) (h₀₂ : Disjoint S₀ S₂) (h₁₂ : Disjoint S₁ S₂)
    (huniv : S₀ ∪ S₁ ∪ S₂ = Set.univ) (h₀ : S₀.Nonempty) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    let m := fun τ : Set σ ↦ stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥τ)
      (coordVarIdeal K (Set.univ : Set ↥τ) : Submodule (MvPolynomial ↥τ K) (MvPolynomial ↥τ K)))
    (m S₀ + (Nat.card ↥S₂ : ℕ∞)) ⊓ (m S₁ + (Nat.card ↥S₀ : ℕ∞)) ⊓
      (m S₂ + (Nat.card ↥S₁ : ℕ∞)) ⊓ (m S₀ + m S₁ + m S₂) ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        (coordVarIdeal K (Set.univ : Set σ) :
          Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  classical
  cases nonempty_fintype σ
  have _ : Nonempty ↥S₀ := h₀.to_subtype
  have _ : Nonempty ↥S₁ := h₁.to_subtype
  have _ : Nonempty ↥S₂ := h₂.to_subtype
  have _ : Nonempty σ := ⟨h₀.some⟩
  have hsum : Nat.card ↥S₀ + Nat.card ↥S₁ + Nat.card ↥S₂ = Nat.card σ := by
    simp only [Nat.card_eq_fintype_card]
    rw [← Set.toFinset_card S₀, ← Set.toFinset_card S₁, ← Set.toFinset_card S₂,
      ← Finset.card_union_of_disjoint (Set.disjoint_toFinset.mpr h₀₁),
      ← Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr
          ⟨Set.disjoint_toFinset.mpr h₀₂, Set.disjoint_toFinset.mpr h₁₂⟩)]
    have hfin : S₀.toFinset ∪ S₁.toFinset ∪ S₂.toFinset = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
      simpa only [Set.mem_union] using (huniv ▸ Set.mem_univ x : x ∈ S₀ ∪ S₁ ∪ S₂)
    rw [hfin, Finset.card_univ]
  intro m
  refine inf_le_left.trans ?_
  dsimp only [m]
  rw [stanleyDepth_coordVarIdeal_univ_eq, stanleyDepth_coordVarIdeal_univ_eq,
    stanleyDepth_coordVarIdeal_univ_eq, stanleyDepth_coordVarIdeal_univ_eq]
  simp only [← Nat.card_eq_fintype_card, inf_le_iff, ← Nat.cast_add, Nat.cast_le]
  omega

/-- On any finite variable type `σ` with `3 ≤ Nat.card σ`, the homogeneous maximal ideal
`coordVarIdeal K Set.univ` has Stanley depth at least `2`. -/
theorem two_le_stanleyDepth_coordVarIdeal_univ_of_three_le {K σ : Type*} [Field K] [Finite σ]
    (hcard : 3 ≤ Nat.card σ) :
    2 ≤ stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
      (coordVarIdeal K (Set.univ : Set σ) : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  cases nonempty_fintype σ
  rw [Nat.card_eq_fintype_card] at hcard
  have _ : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  rw [stanleyDepth_coordVarIdeal_univ_eq]
  exact_mod_cast (by omega : 2 ≤ (Fintype.card σ + 1) / 2)

/-- Short exact sequence comparison $\mathrm{sdepth}(\mathfrak{m}) \le
\mathrm{sdepth}(S \oplus \mathfrak{m})$ on a finite nonempty variable set `σ`. -/
theorem stanleyDepth_coordVarIdeal_univ_le_prod_self {K σ : Type*} [Field K] [Finite σ]
    [Nonempty σ] :
    stanleyDepth
      (submoduleMultigradedPiece (multigradedPiece K σ)
        (coordVarIdeal K (Set.univ : Set σ))) ≤
      stanleyDepth
        (prodMultigradedPiece (multigradedPiece K σ)
          (submoduleMultigradedPiece (multigradedPiece K σ)
            (coordVarIdeal K (Set.univ : Set σ)))) := by
  cases nonempty_fintype σ
  classical
  let S := MvPolynomial σ K
  let 𝔪 : Submodule S S := coordVarIdeal K (Set.univ : Set σ)
  let 𝔐 := submoduleMultigradedPiece (multigradedPiece K σ) 𝔪
  let ℳprod := prodMultigradedPiece (multigradedPiece K σ) 𝔐
  let _ : DirectSum.Decomposition 𝔐 :=
    submoduleDecomposition (isMonomialIdeal_coordVarIdeal K Set.univ).isHomogeneous_multigradedPiece
  let _ : DirectSum.Decomposition ℳprod := prodDecomposition (multigradedPiece K σ) 𝔐
  let f : S →ₗ[S] S × ↥𝔪 := LinearMap.inl S S ↥𝔪
  let g : S × ↥𝔪 →ₗ[S] ↥𝔪 := LinearMap.snd S S ↥𝔪
  have hf_inj : Function.Injective f := fun _ _ h ↦ congrArg Prod.fst h
  have hexact : Function.Exact f g := by
    rintro ⟨x, y⟩
    change y = 0 ↔ ∃ u : S, (u, (0 : ↥𝔪)) = (x, y)
    exact ⟨fun hy ↦ ⟨x, Prod.ext rfl hy.symm⟩, fun ⟨_, hu⟩ ↦ (congrArg Prod.snd hu).symm⟩
  have hg_surj : Function.Surjective g := fun y ↦ ⟨(0, y), rfl⟩
  have hf_hom : ∀ a u, u ∈ multigradedPiece K σ a → f u ∈ ℳprod a :=
    fun a u hu ↦ ⟨hu, (𝔐 a).zero_mem⟩
  have hg_hom : ∀ a x, x ∈ ℳprod a → g x ∈ 𝔐 a :=
    fun _ _ hx ↦ hx.2
  have hmin := min_stanleyDepth_le_of_exact hf_inj hexact hg_surj hf_hom hg_hom
  have hle_self : stanleyDepth 𝔐 ≤ stanleyDepth (multigradedPiece K σ) := by
    change stanleyDepth
      (submoduleMultigradedPiece (multigradedPiece K σ) (coordVarIdeal K (Set.univ : Set σ))) ≤ _
    rw [stanleyDepth_coordVarIdeal_univ_eq, stanleyDepth_self, Nat.cast_le]
    have hpos : 0 < Fintype.card σ := Fintype.card_pos
    omega
  rwa [min_eq_right hle_self] at hmin

end MaximalIdealDepth

/-! ### 4. Concrete benchmark and hypothesis-sharpness witnesses -/

section Witnesses

/-- Over `ℚ[X₀, X₁, X₂]`, the homogeneous maximal ideal has Stanley depth `2 = ⌈3 / 2⌉`. -/
theorem stanleyDepth_coordVarIdeal_univ_fin_three_rat :
    stanleyDepth
      (submoduleMultigradedPiece (multigradedPiece ℚ (Fin 3))
        (coordVarIdeal ℚ (Set.univ : Set (Fin 3)))) = 2 := by
  rw [stanleyDepth_coordVarIdeal_univ_eq]
  norm_num

/-- Over `ℚ[X₀, X₁, X₂, X₃]`, the homogeneous maximal ideal has Stanley depth `2 = ⌈4 / 2⌉`. -/
theorem stanleyDepth_coordVarIdeal_univ_fin_four_rat :
    stanleyDepth
      (submoduleMultigradedPiece (multigradedPiece ℚ (Fin 4))
        (coordVarIdeal ℚ (Set.univ : Set (Fin 4)))) = 2 := by
  rw [stanleyDepth_coordVarIdeal_univ_eq]
  norm_num

/-- Over any field, the homogeneous maximal ideal in `9` variables has Stanley depth `5`. -/
theorem stanleyDepth_coordVarIdeal_univ_fin_nine {K : Type*} [Field K] :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K (Fin 9))
        (coordVarIdeal K (Set.univ : Set (Fin 9)) :
          Submodule (MvPolynomial (Fin 9) K) (MvPolynomial (Fin 9) K))) = 5 := by
  rw [stanleyDepth_coordVarIdeal_univ_eq]
  norm_num

/-- Sharpness of `[Nonempty σ]`: on `Empty`, `coordVarIdeal ℚ Set.univ = ⊥` is the zero module and
has Stanley depth `⊤` rather than `((0 + 1) / 2 : ℕ) = 0`. -/
theorem stanleyDepth_coordVarIdeal_univ_empty_rat :
    stanleyDepth
      (submoduleMultigradedPiece (multigradedPiece ℚ Empty)
        (coordVarIdeal ℚ (Set.univ : Set Empty))) = ⊤ := by
  have hemp : (Set.univ : Set Empty) = ∅ := Set.eq_empty_of_isEmpty Set.univ
  have hbot : coordVarIdeal ℚ (Set.univ : Set Empty) = ⊥ := by
    rw [hemp, coordVarIdeal_empty]
  have : Subsingleton ↥(coordVarIdeal ℚ (Set.univ : Set Empty)) := by
    rw [hbot]
    infer_instance
  exact stanleyDepth_of_subsingleton _

/-- Positive and negative benchmark witnesses for `IsIntervalPartition` on `{S : Finset (Fin 3) |
S.Nonempty}`: the explicit 4-interval cyclic partition `[{0,1,2}, {0,1,2}]`, `[{0}, {0,1}]`,
`[{1}, {1,2}]`, `[{2}, {2,0}]` achieves minimum top size `2`, whereas enlarging `{0, 1}` to
`{0, 1, 2}` covers `{0, 1, 2}` twice and fails uniqueness. -/
theorem exists_isIntervalPartition_fin_three_nonempty_and_not :
    (∃ u v : Fin 4 → Finset (Fin 3),
      IsIntervalPartition {S : Finset (Fin 3) | S.Nonempty} u v ∧
        ∀ i : Fin 4, 2 ≤ (v i).card) ∧
    (∃ u v : Fin 4 → Finset (Fin 3),
      ¬ IsIntervalPartition {S : Finset (Fin 3) | S.Nonempty} u v) := by
  let u₀ : Fin 4 → Finset (Fin 3) := ![{0, 1, 2}, {0}, {1}, {2}]
  let v₀ : Fin 4 → Finset (Fin 3) := ![{0, 1, 2}, {0, 1}, {1, 2}, {2, 0}]
  let v₁ : Fin 4 → Finset (Fin 3) := ![{0, 1, 2}, {0, 1, 2}, {1, 2}, {2, 0}]
  refine ⟨⟨u₀, v₀, ?_, ?_⟩, ⟨u₀, v₁, fun hbad ↦ ?_⟩⟩
  · rw [isIntervalPartition_iff]
    refine ⟨fun i ↦ ⟨by fin_cases i <;> decide, fun S h1 _ ↦ ?_⟩, fun S hS ↦ ?_⟩
    · have hne : (u₀ i).Nonempty := by
        fin_cases i <;> decide
      exact hne.mono h1
    · have hall : ∀ T ∈ (Finset.univ : Finset (Fin 3)).powerset, T.Nonempty →
          (∃ i : Fin 4, u₀ i ⊆ T ∧ T ⊆ v₀ i) ∧
          (∀ i j : Fin 4, u₀ i ⊆ T ∧ T ⊆ v₀ i →
            u₀ j ⊆ T ∧ T ⊆ v₀ j → i = j) := by decide
      obtain ⟨⟨i, hi⟩, huniq⟩ := hall S (Finset.mem_powerset.mpr (Finset.subset_univ S)) hS
      exact ⟨i, hi, fun j hj ↦ huniq j i hj hi⟩
  · decide
  · obtain ⟨_, _, huniq⟩ := (isIntervalPartition_iff.mp hbad).2 {0, 1, 2} (by decide)
    have h0 : u₀ 0 ⊆ {0, 1, 2} ∧ {0, 1, 2} ⊆ v₁ 0 := by decide
    have h1 : u₀ 1 ⊆ {0, 1, 2} ∧ {0, 1, 2} ⊆ v₁ 1 := by decide
    have heq : (0 : Fin 4) = 1 := (huniq 0 h0).trans (huniq 1 h1).symm
    exact absurd heq (by decide)

end Witnesses

end MvPolynomial

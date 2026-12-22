module

public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Jacobson Radical, Prime Avoidance, and Irreducible Separation on the Maximal Spectrum

This module develops maximal-spectrum characterizations of the Jacobson radical of a commutative
ring, $1$-dimensional radical divisibility into powers of Jacobson radical and maximal-ideal
elements, finite Prime Avoidance and indicator separation on `MaximalSpectrum`, irreducible
maximal-support separation in atomic rings and rings with well-founded proper nonunit divisibility
(`WfDvdMonoid`), and a concrete non-vacuity witness over $\mathbb{Z}$.

## Main declarations

- `PaperLib.Ideal.mem_jacobson_bot_iff_forall_isMaximal`,
  `PaperLib.Ideal.mem_jacobson_bot_iff_forall_maximalSpectrum`,
  `PaperLib.Ring.mem_jacobson_iff_forall_maximalSpectrum`: membership in the Jacobson radical
  $\mathcal{J}(D)$ characterized by membership in every maximal ideal $M \in \mathrm{Max}(D)$.
- `PaperLib.Ideal.not_isUnit_of_mem_jacobson_bot`, `PaperLib.Ring.not_isUnit_of_mem_jacobson`:
  in a nontrivial commutative ring, no element of the Jacobson radical is a unit.
- `PaperLib.Ideal.exists_dvd_pow_of_mem_jacobson_bot`,
  `PaperLib.Ideal.exists_dvd_pow_of_mem_jacobson_bot_of_ne_zero`,
  `PaperLib.Ring.exists_dvd_pow_of_mem_jacobson_of_ne_zero`: in a $1$-dimensional integral
  domain $D$, every nonzero element divides a power of any element of $\mathcal{J}(D)$.
- `PaperLib.Ring.DimensionLEOne.exists_localization_dvd_pow_of_mem`: in a $1$-dimensional
  commutative ring $D$, the image of any nonzero $j_0 \in D$ divides a power of the image of any
  $x \in M$ in $D_M$.
- `PaperLib.MaximalSpectrum.subset_biUnion_iff`, `PaperLib.MaximalSpectrum.finsetInf_le_iff`,
  `PaperLib.MaximalSpectrum.exists_mem_finset_and_notMem_of_disjoint`,
  `PaperLib.MaximalSpectrum.exists_mem_iff_of_finite`,
  `PaperLib.MaximalSpectrum.exists_mem_and_forall_notMem_of_notMem`,
  `PaperLib.MaximalSpectrum.exists_mem_and_forall_notMem_of_finite`,
  `PaperLib.MaximalSpectrum.exists_ne_zero_mem_and_forall_notMem_of_notMem`: Prime Avoidance and
  separation of disjoint finite subsets of `MaximalSpectrum`.
- `PaperLib.exists_irreducible_dvd_and_mem_and_forall_notMem_of_associated_prod`,
  `PaperLib.MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_notMem`,
  `PaperLib.MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_nonempty`,
  `PaperLib.MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_finite`,
  `PaperLib.MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_wfDvdMonoid`: irreducible
  maximal support separation $\pi \in M \setminus \bigcup_{Q \in S} Q$ under atomic factorization
  or well-founded proper nonunit divisibility (`WfDvdMonoid`).
- `PaperLib.MaximalSpectrum.intSpanPrime`, `PaperLib.MaximalSpectrum.intSpanPrime_def`,
  `PaperLib.MaximalSpectrum.intSpanPrime_asIdeal`, `PaperLib.MaximalSpectrum.intSpanPrime_eq_iff`,
  `PaperLib.Int.prime_five`, `PaperLib.MaximalSpectrum.pairwise_ne_intSpanPrime_two_three_five`,
  `PaperLib.MaximalSpectrum.irreducible_two_mem_intSpanPrime_and_notMem`,
  `PaperLib.MaximalSpectrum.exists_irreducible_mem_intSpanPrime_two_and_notMem_three_five`:
  concrete non-vacuity witness on $\mathrm{Max}(\mathbb{Z})$ separating $(2)$ from $\{(3), (5)\}$.

## Source correspondence

- Subsection:
  `PaperLib.Ideal.mem_jacobson_bot_iff_forall_maximalSpectrum`,
  `PaperLib.Ring.mem_jacobson_iff_forall_maximalSpectrum`,
  `PaperLib.Ideal.exists_dvd_pow_of_mem_jacobson_bot`,
  `PaperLib.MaximalSpectrum.subset_biUnion_iff`,
  `PaperLib.MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_notMem`,
  `PaperLib.MaximalSpectrum.intSpanPrime`.
- Lemma:
  `PaperLib.Ideal.mem_jacobson_bot_iff_forall_isMaximal`,
  `PaperLib.Ideal.mem_jacobson_bot_iff_forall_maximalSpectrum`,
  `PaperLib.Ring.mem_jacobson_iff_forall_maximalSpectrum`,
  `PaperLib.Ideal.not_isUnit_of_mem_jacobson_bot`,
  `PaperLib.Ring.not_isUnit_of_mem_jacobson`.
- Theorem:
  `PaperLib.Ideal.exists_dvd_pow_of_mem_jacobson_bot`,
  `PaperLib.Ideal.exists_dvd_pow_of_mem_jacobson_bot_of_ne_zero`,
  `PaperLib.Ring.exists_dvd_pow_of_mem_jacobson_of_ne_zero`,
  `PaperLib.Ring.DimensionLEOne.exists_localization_dvd_pow_of_mem`.
- Lemma:
  `PaperLib.MaximalSpectrum.subset_biUnion_iff`, `PaperLib.MaximalSpectrum.finsetInf_le_iff`,
  `PaperLib.MaximalSpectrum.exists_mem_finset_and_notMem_of_disjoint`,
  `PaperLib.MaximalSpectrum.exists_mem_iff_of_finite`,
  `PaperLib.MaximalSpectrum.exists_mem_and_forall_notMem_of_notMem`,
  `PaperLib.MaximalSpectrum.exists_mem_and_forall_notMem_of_finite`,
  `PaperLib.MaximalSpectrum.exists_ne_zero_mem_and_forall_notMem_of_notMem`.
- Theorem:
  `PaperLib.exists_irreducible_dvd_and_mem_and_forall_notMem_of_associated_prod`,
  `PaperLib.MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_notMem`,
  `PaperLib.MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_nonempty`,
  `PaperLib.MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_finite`,
  `PaperLib.MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_wfDvdMonoid`.
- Example:
  `PaperLib.MaximalSpectrum.intSpanPrime`,
  `PaperLib.MaximalSpectrum.intSpanPrime_def`,
  `PaperLib.MaximalSpectrum.intSpanPrime_asIdeal`,
  `PaperLib.MaximalSpectrum.intSpanPrime_eq_iff`,
  `PaperLib.Int.prime_five`,
  `PaperLib.MaximalSpectrum.pairwise_ne_intSpanPrime_two_three_five`,
  `PaperLib.MaximalSpectrum.irreducible_two_mem_intSpanPrime_and_notMem`,
  `PaperLib.MaximalSpectrum.exists_irreducible_mem_intSpanPrime_two_and_notMem_three_five`.
-/

public section

namespace PaperLib

section JacobsonCharacterization

variable {D : Type*} [CommRing D]

/-- Let $D$ be a commutative ring and $j \in D$. Then $j$ belongs to the Jacobson radical
`Ideal.jacobson (⊥ : Ideal D)` if and only if $j \in M$ for every maximal ideal $M$ of $D$. -/
theorem Ideal.mem_jacobson_bot_iff_forall_isMaximal {j : D} :
    j ∈ _root_.Ideal.jacobson (⊥ : _root_.Ideal D) ↔ ∀ M : _root_.Ideal D, M.IsMaximal → j ∈ M := by
  simp [_root_.Ideal.jacobson, Submodule.mem_sInf]

/-- Let $D$ be a commutative ring and $j \in D$. Then $j$ belongs to the Jacobson radical
`Ideal.jacobson (⊥ : Ideal D)` if and only if $j \in M$ for every $M \in \mathrm{Max}(D)$. -/
theorem Ideal.mem_jacobson_bot_iff_forall_maximalSpectrum {j : D} :
    j ∈ _root_.Ideal.jacobson (⊥ : _root_.Ideal D) ↔
      ∀ M : _root_.MaximalSpectrum D, j ∈ M.asIdeal := by
  rw [Ideal.mem_jacobson_bot_iff_forall_isMaximal]
  exact ⟨fun h M ↦ h M.asIdeal M.isMaximal, fun h M hM ↦ h ⟨M, hM⟩⟩

/-- Let $D$ be a commutative ring and $j \in D$. Then $j$ belongs to the Jacobson radical
$\mathcal{J}(D)$ (`Ring.jacobson D`) if and only if $j \in M$ for every
$M \in \mathrm{Max}(D)$. -/
theorem Ring.mem_jacobson_iff_forall_maximalSpectrum {j : D} :
    j ∈ _root_.Ring.jacobson D ↔ ∀ M : _root_.MaximalSpectrum D, j ∈ M.asIdeal := by
  rw [← _root_.Ideal.jacobson_bot, Ideal.mem_jacobson_bot_iff_forall_maximalSpectrum]

/-- In a nontrivial commutative ring $D$, no element of `Ideal.jacobson (⊥ : Ideal D)` is a
unit. -/
theorem Ideal.not_isUnit_of_mem_jacobson_bot [Nontrivial D] {j : D}
    (hj : j ∈ _root_.Ideal.jacobson (⊥ : _root_.Ideal D)) : ¬ IsUnit j := by
  intro hu
  obtain ⟨M, hM, _⟩ := (⊥ : _root_.Ideal D).exists_le_maximal bot_ne_top
  exact hM.ne_top
    (_root_.Ideal.eq_top_of_isUnit_mem M
      (Ideal.mem_jacobson_bot_iff_forall_isMaximal.mp hj M hM) hu)

/-- In a nontrivial commutative ring $D$, no element of the Jacobson radical $\mathcal{J}(D)$
(`Ring.jacobson D`) is a unit. -/
theorem Ring.not_isUnit_of_mem_jacobson [Nontrivial D] {j : D}
    (hj : j ∈ _root_.Ring.jacobson D) : ¬ IsUnit j := by
  rw [← _root_.Ideal.jacobson_bot] at hj
  exact Ideal.not_isUnit_of_mem_jacobson_bot hj

end JacobsonCharacterization

section DimensionLEOneDomainDivisibility

open scoped nonZeroDivisors

variable {D : Type*} [CommRing D] [IsDomain D] [_root_.Ring.DimensionLEOne D]

/-- In a $1$-dimensional integral domain $D$, if $j$ belongs to `Ideal.jacobson (⊥ : Ideal D)`,
then for every $x \in D^0$ there exists $n \in \mathbb{N}$ such that $(x : D) \mid j^n$. -/
theorem Ideal.exists_dvd_pow_of_mem_jacobson_bot {j : D}
    (hj : j ∈ _root_.Ideal.jacobson (⊥ : _root_.Ideal D)) (x : D⁰) :
    ∃ n : ℕ, (x : D) ∣ j ^ n := by
  have hrad : j ∈ (_root_.Ideal.span {(x : D)}).radical := by
    rw [_root_.Ideal.radical_eq_sInf, _root_.Ideal.mem_sInf]
    rintro P ⟨hxP, hP⟩
    have hPne : P ≠ ⊥ := by
      rintro rfl
      exact nonZeroDivisors.ne_zero x.property
        (_root_.Ideal.mem_bot.mp (hxP (_root_.Ideal.mem_span_singleton_self (x : D))))
    have hPmax : P.IsMaximal := hP.isMaximal hPne
    exact Ideal.mem_jacobson_bot_iff_forall_maximalSpectrum.mp hj ⟨P, hPmax⟩
  obtain ⟨n, hn⟩ := hrad
  exact ⟨n, _root_.Ideal.mem_span_singleton.mp hn⟩

/-- In a $1$-dimensional integral domain $D$, if $j$ belongs to `Ideal.jacobson (⊥ : Ideal D)`,
then for every nonzero $x \in D$ there exists $n \in \mathbb{N}$ such that $x \mid j^n$. -/
theorem Ideal.exists_dvd_pow_of_mem_jacobson_bot_of_ne_zero {j x : D}
    (hj : j ∈ _root_.Ideal.jacobson (⊥ : _root_.Ideal D)) (hx : x ≠ 0) :
    ∃ n : ℕ, x ∣ j ^ n :=
  Ideal.exists_dvd_pow_of_mem_jacobson_bot hj ⟨x, mem_nonZeroDivisors_of_ne_zero hx⟩

/-- In a $1$-dimensional integral domain $D$, if $j$ belongs to the Jacobson radical
$\mathcal{J}(D)$ (`Ring.jacobson D`), then for every nonzero $x \in D$ there exists
$n \in \mathbb{N}$ such that $x \mid j^n$. -/
theorem Ring.exists_dvd_pow_of_mem_jacobson_of_ne_zero {j x : D}
    (hj : j ∈ _root_.Ring.jacobson D) (hx : x ≠ 0) :
    ∃ n : ℕ, x ∣ j ^ n := by
  rw [← _root_.Ideal.jacobson_bot] at hj
  exact Ideal.exists_dvd_pow_of_mem_jacobson_bot_of_ne_zero hj hx

end DimensionLEOneDomainDivisibility

section DimensionLEOneLocalizationDivisibility

variable {D : Type*} [CommRing D] [_root_.Ring.DimensionLEOne D]

/-- In a $1$-dimensional commutative ring $D$, if $M$ is a maximal ideal, $x \in M$, and
$j_0 \ne 0$, then the image of $j_0$ divides a power of the image of $x$ in the localization
$D_M$. -/
theorem Ring.DimensionLEOne.exists_localization_dvd_pow_of_mem
    (M : _root_.Ideal D) [M.IsMaximal] {x j₀ : D} (hxM : x ∈ M) (hj₀0 : j₀ ≠ 0) :
    ∃ m : ℕ,
      algebraMap D (Localization.AtPrime M) j₀ ∣
        algebraMap D (Localization.AtPrime M) (x ^ m) := by
  have hrad : algebraMap D (Localization.AtPrime M) x ∈
      (_root_.Ideal.span {algebraMap D (Localization.AtPrime M) j₀}).radical := by
    rw [_root_.Ideal.radical_eq_sInf, _root_.Ideal.mem_sInf]
    rintro Q ⟨hjQ, hQ⟩
    let P : _root_.Ideal D := Q.comap (algebraMap D (Localization.AtPrime M))
    have hP : P.IsPrime := hQ.comap (algebraMap D (Localization.AtPrime M))
    have hPne : P ≠ ⊥ := by
      rintro hbot
      have hjP : j₀ ∈ P := hjQ (_root_.Ideal.mem_span_singleton_self _)
      rw [hbot, _root_.Ideal.mem_bot] at hjP
      exact hj₀0 hjP
    have hPmax : P.IsMaximal := hP.isMaximal hPne
    have hPM : P ≤ M := fun p hp ↦ by
      by_contra hpM
      exact hQ.ne_top (_root_.Ideal.eq_top_of_isUnit_mem Q hp
        (IsLocalization.map_units (Localization.AtPrime M) (⟨p, hpM⟩ : M.primeCompl)))
    have hPeM : P = M := hPmax.eq_of_le (inferInstance : M.IsMaximal).ne_top hPM
    change x ∈ P
    rw [hPeM]
    exact hxM
  obtain ⟨m, hm⟩ := hrad
  rw [← map_pow] at hm
  exact ⟨m, _root_.Ideal.mem_span_singleton.mp hm⟩

end DimensionLEOneLocalizationDivisibility

section PrimeAvoidanceAndIrreducibleSeparation

variable {D : Type*} [CommRing D]

/-- Prime Avoidance for a finite set of maximal ideals: for any finite set $S$ in
`MaximalSpectrum D` and any ideal $I$ of $D$, $I \subseteq \bigcup_{Q \in S} Q$ if and only if
there exists $Q \in S$ such that $I \le Q$. -/
theorem MaximalSpectrum.subset_biUnion_iff
    {S : Finset (_root_.MaximalSpectrum D)} {I : _root_.Ideal D} :
    ((I : Set D) ⊆ ⋃ Q ∈ S, (Q.asIdeal : Set D)) ↔ ∃ Q ∈ S, I ≤ Q.asIdeal := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨Q₀, _⟩
  · simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, false_and, exists_false,
      iff_false]
    intro h
    exact h I.zero_mem
  · simpa using
      _root_.Ideal.subset_union_prime Q₀ Q₀ (s := S) (fun Q _ _ _ ↦ Q.isMaximal.isPrime)

/-- For any finite set $S$ of maximal ideals of a commutative ring $D$ and any maximal ideal
$M \in \mathrm{Max}(D)$, the infimum $\bigcap_{Q \in S} Q$ is contained in $M$ if and only if
$M \in S$. -/
@[simp, grind =]
theorem MaximalSpectrum.finsetInf_le_iff {S : Finset (_root_.MaximalSpectrum D)}
    {M : _root_.MaximalSpectrum D} :
    S.inf _root_.MaximalSpectrum.asIdeal ≤ M.asIdeal ↔ M ∈ S := by
  classical
  induction S using Finset.cons_induction with
  | empty =>
    simp only [Finset.inf_empty, top_le_iff, Finset.notMem_empty, iff_false]
    exact M.isMaximal.ne_top
  | cons Q s hQs ih =>
    rw [Finset.inf_cons, Finset.mem_cons]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases M.isMaximal.isPrime.inf_le.mp h with hQM | hsM
      · exact Or.inl
          (_root_.MaximalSpectrum.ext (Q.isMaximal.eq_of_le M.isMaximal.ne_top hQM)).symm
      · exact Or.inr (ih.mp hsM)
    · rcases h with rfl | hMs
      · exact inf_le_left
      · exact inf_le_of_right_le (ih.mpr hMs)

/-- For any two disjoint finite sets $S_1, S_2 \subseteq \mathrm{Max}(D)$ of maximal ideals in a
commutative ring $D$, there exists $c \in D$ such that $c \in M$ for all $M \in S_1$ and
$c \notin Q$ for all $Q \in S_2$. -/
theorem MaximalSpectrum.exists_mem_finset_and_notMem_of_disjoint
    {S₁ S₂ : Finset (_root_.MaximalSpectrum D)} (hdisj : Disjoint S₁ S₂) :
    ∃ c : D, (∀ M ∈ S₁, c ∈ M.asIdeal) ∧ (∀ Q ∈ S₂, c ∉ Q.asIdeal) := by
  have hnot :
      ¬ (((S₁.inf _root_.MaximalSpectrum.asIdeal : _root_.Ideal D) : Set D) ⊆
        ⋃ Q ∈ S₂, (Q.asIdeal : Set D)) := by
    rw [MaximalSpectrum.subset_biUnion_iff]
    rintro ⟨Q, hQS₂, hle⟩
    exact Finset.disjoint_left.mp hdisj (MaximalSpectrum.finsetInf_le_iff.mp hle) hQS₂
  obtain ⟨c, hc₁, hc₂⟩ := Set.not_subset.mp hnot
  rw [SetLike.mem_coe, Submodule.mem_finsetInf] at hc₁
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hc₂
  exact ⟨c, hc₁, hc₂⟩

/-- In a commutative ring $D$ with finite maximal spectrum, any predicate
$P : \mathrm{Max}(D) \to \mathrm{Prop}$ is cut out by a single element $c \in D$ satisfying
$c \in M \iff P(M)$ for all $M \in \mathrm{Max}(D)$. -/
theorem MaximalSpectrum.exists_mem_iff_of_finite [Finite (_root_.MaximalSpectrum D)]
    (P : _root_.MaximalSpectrum D → Prop) :
    ∃ c : D, ∀ M : _root_.MaximalSpectrum D, c ∈ M.asIdeal ↔ P M := by
  classical
  cases nonempty_fintype (_root_.MaximalSpectrum D)
  have hdisj :
      Disjoint (Finset.univ.filter P) (Finset.univ.filter fun M ↦ ¬ P M) :=
    Finset.disjoint_filter.mpr fun _ _ hP hnP ↦ hnP hP
  obtain ⟨c, hc₁, hc₂⟩ := MaximalSpectrum.exists_mem_finset_and_notMem_of_disjoint hdisj
  refine ⟨c, fun M ↦ ⟨fun hcM ↦ by_contra fun hnP ↦ ?_, fun hPM ↦ ?_⟩⟩
  · exact hc₂ M (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hnP⟩) hcM
  · exact hc₁ M (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hPM⟩)

/-- By Prime Avoidance, for any finite set $S$ of maximal ideals of a commutative ring $D$ and any
maximal ideal $M \notin S$, there exists $x \in M$ such that $x \notin Q$ for all $Q \in S$. -/
theorem MaximalSpectrum.exists_mem_and_forall_notMem_of_notMem
    {S : Finset (_root_.MaximalSpectrum D)} {M : _root_.MaximalSpectrum D} (hM : M ∉ S) :
    ∃ x : D, x ∈ M.asIdeal ∧ ∀ Q ∈ S, x ∉ Q.asIdeal := by
  obtain ⟨x, hxM, hxS⟩ :=
    MaximalSpectrum.exists_mem_finset_and_notMem_of_disjoint
      (Finset.disjoint_singleton_left.mpr hM)
  exact ⟨x, hxM M (Finset.mem_singleton_self M), hxS⟩

/-- By Prime Avoidance, for any finite subset $S \subseteq \mathrm{Max}(D)$ of maximal ideals and
any maximal ideal $M \notin S$, there exists $x \in M$ such that $x \notin Q$ for all
$Q \in S$. -/
theorem MaximalSpectrum.exists_mem_and_forall_notMem_of_finite
    {S : Set (_root_.MaximalSpectrum D)} (hS : S.Finite) {M : _root_.MaximalSpectrum D}
    (hM : M ∉ S) : ∃ x : D, x ∈ M.asIdeal ∧ ∀ Q ∈ S, x ∉ Q.asIdeal := by
  obtain ⟨x, hxM, hxS⟩ :=
    MaximalSpectrum.exists_mem_and_forall_notMem_of_notMem (S := hS.toFinset) (by simpa using hM)
  exact ⟨x, hxM, fun Q hQ ↦ hxS Q (hS.mem_toFinset.mpr hQ)⟩

/-- For any finite set $S$ of maximal ideals of a commutative ring $D$ and any nonzero maximal
ideal $M \notin S$ ($M \ne \bot$), there exists a nonzero nonunit $x \in M$ such that $x \notin Q$
for all $Q \in S$. -/
theorem MaximalSpectrum.exists_ne_zero_mem_and_forall_notMem_of_notMem
    {S : Finset (_root_.MaximalSpectrum D)} {M : _root_.MaximalSpectrum D} (hM : M ∉ S)
    (hM0 : M.asIdeal ≠ ⊥) :
    ∃ x : D, x ≠ 0 ∧ ¬ IsUnit x ∧ x ∈ M.asIdeal ∧ ∀ Q ∈ S, x ∉ Q.asIdeal := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨Q₀, hQ₀⟩
  · obtain ⟨x, hxM, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
    have hnu : ¬ IsUnit x :=
      fun hu ↦ M.isMaximal.ne_top (_root_.Ideal.eq_top_of_isUnit_mem _ hxM hu)
    exact ⟨x, hx0, hnu, hxM, by simp⟩
  · obtain ⟨x, hxM, hxS⟩ := MaximalSpectrum.exists_mem_and_forall_notMem_of_notMem hM
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hxS Q₀ hQ₀ Q₀.asIdeal.zero_mem
    have hnu : ¬ IsUnit x :=
      fun hu ↦ M.isMaximal.ne_top (_root_.Ideal.eq_top_of_isUnit_mem _ hxM hu)
    exact ⟨x, hx0, hnu, hxM, hxS⟩

/-- If an element $x \in M$ avoiding every ideal in $S$ is associated to the product of a multiset
$L$ of irreducible elements, then some irreducible $\pi \in L$ divides $x$, belongs to $M$, and
avoids every ideal in $S$. -/
theorem exists_irreducible_dvd_and_mem_and_forall_notMem_of_associated_prod
    {S : Set (_root_.MaximalSpectrum D)} {M : _root_.MaximalSpectrum D} {x : D}
    (hxM : x ∈ M.asIdeal) (hxS : ∀ Q ∈ S, x ∉ Q.asIdeal)
    {L : Multiset D} (hL_irr : ∀ p ∈ L, Irreducible p) (hL_prod : Associated L.prod x) :
    ∃ π ∈ L, Irreducible π ∧ π ∣ x ∧ π ∈ M.asIdeal ∧ ∀ Q ∈ S, π ∉ Q.asIdeal := by
  have hL_dvd : L.prod ∣ x := hL_prod.dvd
  obtain ⟨u, hu⟩ := hL_prod
  have hprod_mem : L.prod ∈ M.asIdeal := by
    have hmul : L.prod * (u : D) ∈ M.asIdeal := hu.symm ▸ hxM
    exact (M.isMaximal.isPrime.mem_or_mem hmul).resolve_right fun huM ↦
      M.isMaximal.ne_top (M.asIdeal.eq_top_of_isUnit_mem huM u.isUnit)
  obtain ⟨π, hπL, hπM⟩ := (M.isMaximal.isPrime.multiset_prod_mem_iff_exists_mem L).mp hprod_mem
  have hπx : π ∣ x := dvd_trans (Multiset.dvd_prod hπL) hL_dvd
  refine ⟨π, hπL, hL_irr π hπL, hπx, hπM, fun Q hQS hπQ ↦ ?_⟩
  exact hxS Q hQS (Q.asIdeal.mem_of_dvd hπx hπQ)

/-- In a commutative ring $D$ in which every nonzero nonunit factors into irreducibles, for any
finite set $S$ of maximal ideals and any nonzero maximal ideal $M \notin S$, there exists an
irreducible element $\pi \in M \setminus \bigcup_{Q \in S} Q$. -/
theorem MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_notMem
    (hatom : ∀ a : D, a ≠ 0 → ¬ IsUnit a →
      ∃ L : Multiset D, (∀ p ∈ L, Irreducible p) ∧ Associated L.prod a)
    {S : Finset (_root_.MaximalSpectrum D)} {M : _root_.MaximalSpectrum D} (hM : M ∉ S)
    (hM0 : M.asIdeal ≠ ⊥) :
    ∃ π : D, Irreducible π ∧ π ∈ M.asIdeal ∧ ∀ Q ∈ S, π ∉ Q.asIdeal := by
  obtain ⟨x, hx0, hnu, hxM, hxS⟩ :=
    MaximalSpectrum.exists_ne_zero_mem_and_forall_notMem_of_notMem hM hM0
  obtain ⟨L, hL_irr, hL_prod⟩ := hatom x hx0 hnu
  obtain ⟨π, _, hπ_irr, _, hπM, hπS⟩ :=
    exists_irreducible_dvd_and_mem_and_forall_notMem_of_associated_prod
      (S := (↑S : Set (_root_.MaximalSpectrum D))) hxM (fun Q hQ ↦ hxS Q hQ) hL_irr hL_prod
  exact ⟨π, hπ_irr, hπM, fun Q hQ ↦ hπS Q hQ⟩

/-- In a commutative ring $D$ in which every nonzero nonunit factors into irreducibles, for any
nonempty finite set $S$ of maximal ideals and any maximal ideal $M \notin S$, there exists an
irreducible element $\pi \in M \setminus \bigcup_{Q \in S} Q$. -/
theorem MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_nonempty
    (hatom : ∀ a : D, a ≠ 0 → ¬ IsUnit a →
      ∃ L : Multiset D, (∀ p ∈ L, Irreducible p) ∧ Associated L.prod a)
    {S : Finset (_root_.MaximalSpectrum D)} (hS : S.Nonempty)
    {M : _root_.MaximalSpectrum D} (hM : M ∉ S) :
    ∃ π : D, Irreducible π ∧ π ∈ M.asIdeal ∧ ∀ Q ∈ S, π ∉ Q.asIdeal := by
  obtain ⟨Q₀, hQ₀⟩ := hS
  have hM0 : M.asIdeal ≠ ⊥ := by
    rintro hbot
    obtain ⟨x, hxM, hxS⟩ := MaximalSpectrum.exists_mem_and_forall_notMem_of_notMem hM
    rw [hbot, _root_.Ideal.mem_bot] at hxM
    exact hxS Q₀ hQ₀ (hxM ▸ Q₀.asIdeal.zero_mem)
  exact MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_notMem hatom hM hM0

/-- Set-finite formulation of irreducible maximal support separation in a commutative ring $D$ in
which every nonzero nonunit factors into irreducibles. -/
theorem MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_finite
    (hatom : ∀ a : D, a ≠ 0 → ¬ IsUnit a →
      ∃ L : Multiset D, (∀ p ∈ L, Irreducible p) ∧ Associated L.prod a)
    {S : Set (_root_.MaximalSpectrum D)} (hS : S.Finite) {M : _root_.MaximalSpectrum D}
    (hM : M ∉ S) (hM0 : M.asIdeal ≠ ⊥) :
    ∃ π : D, Irreducible π ∧ π ∈ M.asIdeal ∧ ∀ Q ∈ S, π ∉ Q.asIdeal := by
  obtain ⟨π, hπ_irr, hπM, hπS⟩ :=
    MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_notMem hatom
      (S := hS.toFinset) (by simpa using hM) hM0
  exact ⟨π, hπ_irr, hπM, fun Q hQ ↦ hπS Q (hS.mem_toFinset.mpr hQ)⟩

/-- In a commutative ring $D$ with well-founded proper nonunit divisibility (`WfDvdMonoid D`), for
any finite set $S$ of maximal ideals and any nonzero maximal ideal $M \notin S$, there exists an
irreducible element $\pi \in M \setminus \bigcup_{Q \in S} Q$. -/
theorem MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_wfDvdMonoid [WfDvdMonoid D]
    {S : Finset (_root_.MaximalSpectrum D)} {M : _root_.MaximalSpectrum D} (hM : M ∉ S)
    (hM0 : M.asIdeal ≠ ⊥) :
    ∃ π : D, Irreducible π ∧ π ∈ M.asIdeal ∧ ∀ Q ∈ S, π ∉ Q.asIdeal :=
  MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_notMem
    (fun a ha0 _ ↦ WfDvdMonoid.exists_factors a ha0) hM hM0

end PrimeAvoidanceAndIrreducibleSeparation

section IntWitness

/-- The point of $\mathrm{Max}(\mathbb{Z})$ corresponding to the principal ideal $(p)$ generated by
a prime integer $p \in \mathbb{Z}$. -/
@[expose]
def MaximalSpectrum.intSpanPrime {p : ℤ} (hp : Prime p) : _root_.MaximalSpectrum ℤ :=
  ⟨_root_.Ideal.span {p}, PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible⟩

/-- Definitional unfolding of `PaperLib.MaximalSpectrum.intSpanPrime`. -/
theorem MaximalSpectrum.intSpanPrime_def {p : ℤ} (hp : Prime p) :
    MaximalSpectrum.intSpanPrime hp =
      ⟨_root_.Ideal.span {p}, PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible⟩ :=
  rfl

/-- The underlying ideal of `PaperLib.MaximalSpectrum.intSpanPrime hp` is `Ideal.span {p}`. -/
@[simp, grind =]
theorem MaximalSpectrum.intSpanPrime_asIdeal {p : ℤ} (hp : Prime p) :
    (MaximalSpectrum.intSpanPrime hp).asIdeal = _root_.Ideal.span {p} :=
  rfl

/-- Two prime integers $p, q \in \mathbb{Z}$ generate the same maximal ideal in
$\mathrm{Max}(\mathbb{Z})$ if and only if $p$ and $q$ are associated in $\mathbb{Z}$. -/
@[simp, grind =]
theorem MaximalSpectrum.intSpanPrime_eq_iff {p q : ℤ} (hp : Prime p) (hq : Prime q) :
    MaximalSpectrum.intSpanPrime hp = MaximalSpectrum.intSpanPrime hq ↔ Associated p q := by
  rw [_root_.MaximalSpectrum.ext_iff, MaximalSpectrum.intSpanPrime_asIdeal,
    MaximalSpectrum.intSpanPrime_asIdeal, _root_.Ideal.span_singleton_eq_span_singleton]

/-- The integer $5 \in \mathbb{Z}$ is prime. -/
theorem Int.prime_five : Prime (5 : ℤ) :=
  _root_.Int.prime_ofNat_iff.mpr Nat.prime_five

/-- The maximal ideals $2\mathbb{Z}$, $3\mathbb{Z}$, and $5\mathbb{Z}$ are pairwise distinct points
of $\mathrm{Max}(\mathbb{Z})$. -/
theorem MaximalSpectrum.pairwise_ne_intSpanPrime_two_three_five :
    List.Pairwise (· ≠ ·)
      [MaximalSpectrum.intSpanPrime _root_.Int.prime_two,
       MaximalSpectrum.intSpanPrime _root_.Int.prime_three,
       MaximalSpectrum.intSpanPrime Int.prime_five] := by
  rw [List.pairwise_cons, List.pairwise_cons]
  simp only [List.pairwise_singleton, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, and_true, ne_eq, MaximalSpectrum.intSpanPrime_eq_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    · rintro ⟨u, hu⟩
      rcases _root_.Int.units_eq_one_or u with rfl | rfl <;> omega

/-- Concrete non-vacuity witness on $\mathrm{Max}(\mathbb{Z})$: the integer $2$ is irreducible,
belongs to $(2) \in \mathrm{Max}(\mathbb{Z})$, and avoids $(3)$ and $(5)$. -/
theorem MaximalSpectrum.irreducible_two_mem_intSpanPrime_and_notMem :
    Irreducible (2 : ℤ) ∧
      (2 : ℤ) ∈ (MaximalSpectrum.intSpanPrime _root_.Int.prime_two).asIdeal ∧
      (2 : ℤ) ∉ (MaximalSpectrum.intSpanPrime _root_.Int.prime_three).asIdeal ∧
      (2 : ℤ) ∉ (MaximalSpectrum.intSpanPrime Int.prime_five).asIdeal := by
  refine ⟨_root_.Int.prime_two.irreducible, ?_, ?_, ?_⟩
  · simp
  · simp only [MaximalSpectrum.intSpanPrime_asIdeal, _root_.Ideal.mem_span_singleton]
    omega
  · simp only [MaximalSpectrum.intSpanPrime_asIdeal, _root_.Ideal.mem_span_singleton]
    omega

/-- Concrete instantiation of
`PaperLib.MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_wfDvdMonoid` on $\mathbb{Z}$
separating $(2) \in \mathrm{Max}(\mathbb{Z})$ from $\{(3), (5)\}$. -/
theorem MaximalSpectrum.exists_irreducible_mem_intSpanPrime_two_and_notMem_three_five :
    ∃ π : ℤ, Irreducible π ∧
      π ∈ (MaximalSpectrum.intSpanPrime _root_.Int.prime_two).asIdeal ∧
      ∀ Q ∈ ({MaximalSpectrum.intSpanPrime _root_.Int.prime_three,
        MaximalSpectrum.intSpanPrime Int.prime_five} : Set (_root_.MaximalSpectrum ℤ)),
        π ∉ Q.asIdeal := by
  classical
  have h2_mem :
      (2 : ℤ) ∈ (MaximalSpectrum.intSpanPrime _root_.Int.prime_two).asIdeal := by simp
  have hnotMem :
      MaximalSpectrum.intSpanPrime _root_.Int.prime_two ∉
        ({MaximalSpectrum.intSpanPrime _root_.Int.prime_three,
          MaximalSpectrum.intSpanPrime Int.prime_five} : Finset (_root_.MaximalSpectrum ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h23 ↦ MaximalSpectrum.irreducible_two_mem_intSpanPrime_and_notMem.2.2.1
        (h23 ▸ h2_mem),
      fun h25 ↦ MaximalSpectrum.irreducible_two_mem_intSpanPrime_and_notMem.2.2.2
        (h25 ▸ h2_mem)⟩
  obtain ⟨π, hπ_irr, hπ2, hπS⟩ :=
    MaximalSpectrum.exists_irreducible_mem_and_forall_notMem_of_wfDvdMonoid hnotMem (by simp)
  exact ⟨π, hπ_irr, hπ2, fun Q hQ ↦ hπS Q (by simpa using hQ)⟩

end IntWitness

end PaperLib

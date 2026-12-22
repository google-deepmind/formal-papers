module

public import PaperLib.GroupTheory.FiniteAbelian.Davenport
public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
public import TauCeti.GroupTheory.FiniteAbelian.InvariantFactors

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# The Invariant-Factor Bound, Olson's Theorem, and the Non-Cyclic Davenport Gap

This module completes the zero-sum and Davenport-constant theory for finite abelian groups by
introducing the invariant-factor zero-sum bound $D^*(G)$, proving Olson's alternating zero-sum
congruence and the exact Davenport constant of finite abelian $p$-groups (both in cyclic-product
and intrinsic Ulm–Kaplansky form), and establishing the extremal cyclicity characterization
$D(G) = |G| \iff G \text{ is cyclic}$ together with the sharp universal three-quarters non-cyclic
bound $4\,D(G) \le 3\,|G|$ and its Klein-four equality witness
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$.

## Main declarations

* **Invariant-factor zero-sum bound $D^*(G)$**:
  `AddCommGroup.invariantFactorDavenportBound`, `AddCommGroup.invariantFactorDavenportBound_def`,
  `AddCommGroup.invariantFactorDavenportBound_pos`,
  `AddCommGroup.one_le_invariantFactorDavenportBound`,
  `AddCommGroup.invariantFactorDavenportBound_eq_one_iff`,
  `AddCommGroup.invariantFactorDavenportBound_congr`,
  `AddCommGroup.invariantFactorDavenportBound_zmod`,
  `IsAddCyclic.invariantFactorDavenportBound_eq_card`,
  `AddCommGroup.invariantFactorDavenportBound_le_davenportConstant`,
  `CommGroup.invariantFactorDavenportBound`, `IsCyclic.invariantFactorDavenportBound_eq_card`,
  `CommGroup.invariantFactorDavenportBound_le_davenportConstant`.
* **Olson's congruence and exact $p$-group Davenport formulas**:
  `AddCommGroup.sum_neg_one_pow_card_filter_sum_eq_zero`,
  `AddCommGroup.davenportConstant_pi_zmod_prime_pow`,
  `AddCommGroup.davenportConstant_zmod_prime_pow_prod`,
  `IsAddPGroup.davenportConstant_eq_invariantFactorDavenportBound`,
  `IsAddPGroup.invariantFactorDavenportBound_eq_one_add_sum_ulmInvariant`,
  `IsAddPGroup.davenportConstant_eq_one_add_sum_ulmInvariant`,
  `IsPGroup.davenportConstant_eq_invariantFactorDavenportBound`.
* **Extremal cyclicity, three-quarters non-cyclic bound, and Klein-four sharpness**:
  `AddCommGroup.four_mul_davenportConstant_le_three_mul_card_of_not_isAddCyclic`,
  `AddCommGroup.davenportConstant_eq_card_iff_isAddCyclic`,
  `CommGroup.four_mul_davenportConstant_le_three_mul_card_of_not_isCyclic`,
  `CommGroup.davenportConstant_eq_card_iff_isCyclic`,
  `AddCommGroup.davenportConstant_zmod_two_prod_zmod_two`,
  `AddCommGroup.not_isAddCyclic_zmod_two_prod_zmod_two`,
  `AddCommGroup.four_mul_davenportConstant_zmod_two_prod_zmod_two`.
-/

public section

open scoped Pointwise

/-! ### 1. The invariant-factor zero-sum bound $D^*(G)$ -/

namespace AddCommGroup

private lemma list_sum_map_sub_one_eq_fin_sum : ∀ (l : List ℕ),
    (l.map (fun d ↦ d - 1)).sum = ∑ i : Fin l.length, (l[i] - 1)
  | [] => by simp
  | a :: rest => by
    rw [List.map_cons, List.sum_cons, list_sum_map_sub_one_eq_fin_sum rest]
    exact (Fin.sum_univ_succ fun i : Fin (rest.length + 1) ↦ (a :: rest)[i] - 1).symm

section InvariantFactorBoundExplicit

variable (G : Type*) [AddCommGroup G] [Finite G]

/-- The *invariant-factor zero-sum bound* $D^*(G) = 1 + \sum_{i=1}^r (d_i - 1)$ of a finite
additive abelian group $G$, where $d(G) = [d_1, \dots, d_r]$ is
`TauCeti.AddCommGroup.invariantFactors G`. -/
noncomputable def invariantFactorDavenportBound : ℕ :=
  1 + ((TauCeti.AddCommGroup.invariantFactors G).map (fun d ↦ d - 1)).sum

/-- Definitional unfolding of `AddCommGroup.invariantFactorDavenportBound`. -/
theorem invariantFactorDavenportBound_def :
    invariantFactorDavenportBound G =
      1 + ((TauCeti.AddCommGroup.invariantFactors G).map (fun d ↦ d - 1)).sum := by rfl

/-- The invariant-factor zero-sum bound $D^*(G)$ is strictly positive. -/
theorem invariantFactorDavenportBound_pos : 0 < invariantFactorDavenportBound G := by
  rw [invariantFactorDavenportBound_def]; omega

/-- The invariant-factor zero-sum bound satisfies $1 \le D^*(G)$. -/
theorem one_le_invariantFactorDavenportBound : 1 ≤ invariantFactorDavenportBound G :=
  invariantFactorDavenportBound_pos G

/-- **Universal invariant-factor lower bound**: for every finite additive abelian group $G$,
$D^*(G) \le D(G)$. -/
theorem invariantFactorDavenportBound_le_davenportConstant :
    invariantFactorDavenportBound G ≤ davenportConstant G := by
  obtain ⟨e⟩ := TauCeti.AddCommGroup.nonempty_addEquiv_invariantFactors G
  have : ∀ i : Fin (TauCeti.AddCommGroup.invariantFactors G).length,
      NeZero (TauCeti.AddCommGroup.invariantFactors G)[i] := fun i ↦
    ⟨(Nat.zero_lt_one.trans
      (TauCeti.AddCommGroup.one_lt_of_mem_invariantFactors (List.getElem_mem i.isLt))).ne'⟩
  rw [invariantFactorDavenportBound_def, list_sum_map_sub_one_eq_fin_sum, davenportConstant_congr e]
  exact one_add_sum_sub_one_le_davenportConstant_pi_zmod _

end InvariantFactorBoundExplicit

section InvariantFactorBoundImplicit

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]

/-- The invariant-factor bound equals $1$ if and only if $G$ is trivial. -/
@[simp]
theorem invariantFactorDavenportBound_eq_one_iff :
    invariantFactorDavenportBound G = 1 ↔ Subsingleton G := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← TauCeti.AddCommGroup.invariantFactors_eq_nil_iff]
    by_contra hne
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil (TauCeti.AddCommGroup.invariantFactors G) hne
    have hx1 : 1 < x := TauCeti.AddCommGroup.one_lt_of_mem_invariantFactors hx
    have hle : x - 1 ≤ ((TauCeti.AddCommGroup.invariantFactors G).map (fun d ↦ d - 1)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hx)
    rw [invariantFactorDavenportBound_def] at h
    omega
  · rw [invariantFactorDavenportBound_def,
      TauCeti.AddCommGroup.invariantFactors_eq_nil_iff.mpr h]
    rfl

/-- Additive group equivalences preserve the invariant-factor zero-sum bound $D^*(G)$. -/
theorem invariantFactorDavenportBound_congr (e : G ≃+ H) :
    invariantFactorDavenportBound G = invariantFactorDavenportBound H := by
  rw [invariantFactorDavenportBound_def, invariantFactorDavenportBound_def,
    TauCeti.AddCommGroup.invariantFactors_congr e]

end InvariantFactorBoundImplicit

/-- Cyclic evaluation of the invariant-factor zero-sum bound: $D^*(\mathbb{Z}/n\mathbb{Z}) = n$
for every positive integer $n \ge 1$. -/
@[simp]
theorem invariantFactorDavenportBound_zmod (n : ℕ) [NeZero n] :
    invariantFactorDavenportBound (ZMod n) = n := by
  have hn : 0 < n := NeZero.pos n
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
  · exact invariantFactorDavenportBound_eq_one_iff.mpr inferInstance
  · rw [invariantFactorDavenportBound_def, TauCeti.AddCommGroup.invariantFactors_zmod hn1.ne']
    simp; omega

end AddCommGroup

namespace IsAddCyclic

/-- For every finite cyclic additive group $G$, the invariant-factor bound equals $|G|$. -/
theorem invariantFactorDavenportBound_eq_card (G : Type*) [AddCommGroup G] [Finite G]
    [IsAddCyclic G] : AddCommGroup.invariantFactorDavenportBound G = Nat.card G := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  rw [← AddCommGroup.invariantFactorDavenportBound_congr (zmodAddCyclicAddEquiv ‹IsAddCyclic G›),
    AddCommGroup.invariantFactorDavenportBound_zmod]

end IsAddCyclic

namespace CommGroup

section InvariantFactorBound

variable (G : Type*) [CommGroup G] [Finite G]

/-- The *invariant-factor one-product bound* $D^*(G) = D^*(\mathrm{Additive}\,G)$ of a finite
multiplicative commutative group $G$. -/
noncomputable def invariantFactorDavenportBound : ℕ :=
  AddCommGroup.invariantFactorDavenportBound (Additive G)

/-- Definitional unfolding of `CommGroup.invariantFactorDavenportBound` via `Additive G`. -/
theorem invariantFactorDavenportBound_def :
    invariantFactorDavenportBound G =
      AddCommGroup.invariantFactorDavenportBound (Additive G) := by rfl

/-- Strictly positive lower bound $0 < D^*(G)$ for finite multiplicative commutative groups. -/
theorem invariantFactorDavenportBound_pos : 0 < invariantFactorDavenportBound G :=
  AddCommGroup.invariantFactorDavenportBound_pos (Additive G)

/-- Lower bound $1 \le D^*(G)$ for finite multiplicative commutative groups. -/
theorem one_le_invariantFactorDavenportBound : 1 ≤ invariantFactorDavenportBound G :=
  AddCommGroup.one_le_invariantFactorDavenportBound (Additive G)

/-- Universal lower bound $D^*(G) \le D(G)$ for finite multiplicative commutative groups. -/
theorem invariantFactorDavenportBound_le_davenportConstant :
    invariantFactorDavenportBound G ≤ davenportConstant G := by
  rw [invariantFactorDavenportBound_def, davenportConstant_def]
  exact AddCommGroup.invariantFactorDavenportBound_le_davenportConstant (Additive G)

variable {G}

/-- Triviality criterion $D^*(G) = 1 \iff \mathrm{Subsingleton}\,G$ for finite multiplicative
commutative groups. -/
@[simp]
theorem invariantFactorDavenportBound_eq_one_iff :
    invariantFactorDavenportBound G = 1 ↔ Subsingleton G :=
  (AddCommGroup.invariantFactorDavenportBound_eq_one_iff (G := Additive G)).trans
    Additive.toMul.subsingleton_congr

/-- Isomorphism invariance of $D^*(G)$ across multiplicative equivalences. -/
theorem invariantFactorDavenportBound_congr {H : Type*} [CommGroup H] [Finite H] (e : G ≃* H) :
    invariantFactorDavenportBound G = invariantFactorDavenportBound H :=
  AddCommGroup.invariantFactorDavenportBound_congr (MulEquiv.toAdditive e)

end InvariantFactorBound

end CommGroup

namespace IsCyclic

/-- For every finite cyclic multiplicative commutative group $G$, $D^*(G) = |G|$. -/
theorem invariantFactorDavenportBound_eq_card (G : Type*) [CommGroup G] [Finite G] [IsCyclic G] :
    CommGroup.invariantFactorDavenportBound G = Nat.card G := by
  have : IsAddCyclic (Additive G) := isAddCyclic_additive_iff.mpr ‹IsCyclic G›
  exact (IsAddCyclic.invariantFactorDavenportBound_eq_card (Additive G)).trans
    (Nat.card_congr Additive.toMul)

end IsCyclic

/-! ### 2. Olson's alternating congruence and exact $p$-group Davenport formulas -/

namespace AddCommGroup

private lemma prod_single_one {ι A R : Type*} [AddCommMonoid A] [CommSemiring R]
    (s : Finset ι) (f : ι → A) :
    (∏ i ∈ s, AddMonoidAlgebra.single (f i) (1 : R)) =
      AddMonoidAlgebra.single (∑ i ∈ s, f i) (1 : R) := by
  classical
  induction s using Finset.induction with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, AddMonoidAlgebra.single_mul_single, one_mul,
      Finset.sum_insert ha]

private lemma prod_one_sub_single {α A R : Type*} [AddCommMonoid A] [CommRing R]
    (s : Finset α) (h : α → A) :
    (∏ t ∈ s, (1 - AddMonoidAlgebra.single (h t) (1 : R))) =
      ∑ S ∈ s.powerset, AddMonoidAlgebra.single (∑ t ∈ S, h t) ((-1 : R) ^ S.card) := by
  classical
  induction s using Finset.induction with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT himg
      rcases Finset.mem_image.mp himg with ⟨S, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a S))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := fun S₁ hS₁ S₂ hS₂ heq ↦ by
      have ha₁ : a ∉ S₁ := fun hm ↦ ha (Finset.mem_powerset.mp hS₁ hm)
      have ha₂ : a ∉ S₂ := fun hm ↦ ha (Finset.mem_powerset.mp hS₂ hm)
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
        congrArg (Finset.erase · a) heq
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union hdisj,
      Finset.sum_image hinj, sub_mul, one_mul, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have haS : a ∉ S := fun hm ↦ ha (Finset.mem_powerset.mp hS hm)
    rw [AddMonoidAlgebra.single_mul_single, Finset.sum_insert haS,
      Finset.card_insert_of_notMem haS, pow_succ', one_mul, ← AddMonoidAlgebra.single_neg,
      neg_one_mul]

/-- **Olson's alternating zero-sum congruence**: for any prime $p$, finite index type $\iota$,
exponent family $e : \iota \to \mathbb{N}$, and sequence
$g : \mathrm{Fin}\,N \to \prod_{i \in \iota} \mathbb{Z}/p^{e_i}\mathbb{Z}$ of length
$N > \sum_{i \in \iota} (p^{e_i} - 1)$, the alternating sum of $(-1)^{|S|}$ in
$\mathbb{Z}/p\mathbb{Z}$ over all subsets $S \subseteq \mathrm{Fin}\,N$ with
$\sum_{t \in S} g_t = 0$ vanishes. -/
theorem sum_neg_one_pow_card_filter_sum_eq_zero {p : ℕ} (hp : p.Prime)
    {ι : Type*} [Fintype ι] (e : ι → ℕ) {N : ℕ} (hN : ∑ i : ι, (p ^ e i - 1) < N)
    (g : Fin N → ∀ i : ι, ZMod (p ^ e i)) :
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S ↦ ∑ t ∈ S, g t = 0),
      (-1 : ZMod p) ^ S.card) = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : ∀ i : ι, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) hp.ne_zero⟩
  have : CharP (AddMonoidAlgebra (ZMod p) (∀ i : ι, ZMod (p ^ e i))) p :=
    charP_of_injective_algebraMap AddMonoidAlgebra.single_right_injective p
  let u : ι → AddMonoidAlgebra (ZMod p) (∀ i : ι, ZMod (p ^ e i)) :=
    fun i ↦ 1 - AddMonoidAlgebra.single (Pi.single i 1) 1
  have hu_pow (i : ι) {m : ℕ} (hm : p ^ e i ≤ m) : u i ^ m = 0 := by
    have hpe : u i ^ p ^ e i = 0 := by
      rw [sub_pow_char_pow, one_pow, AddMonoidAlgebra.single_pow, one_pow]
      have h0 : (p ^ e i) • (Pi.single i 1 : ∀ j : ι, ZMod (p ^ e j)) = 0 := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [nsmul_eq_mul]
        · simp [hji]
      rw [h0, ← AddMonoidAlgebra.one_def, sub_self]
    rw [← Nat.add_sub_of_le hm, pow_add, hpe, zero_mul]
  let ev : MvPolynomial ι (ZMod p) →+* AddMonoidAlgebra (ZMod p) (∀ i : ι, ZMod (p ^ e i)) :=
    MvPolynomial.eval₂Hom
      (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) (∀ i : ι, ZMod (p ^ e i)))) u
  let P : (∀ i : ι, ZMod (p ^ e i)) → MvPolynomial ι (ZMod p) :=
    fun x ↦ 1 - ∏ i : ι, (1 - MvPolynomial.X i) ^ (x i).val
  have hP_supp (x : ∀ i : ι, ZMod (p ^ e i)) {d : ι →₀ ℕ} (hd : d ∈ (P x).support) :
      1 ≤ ∑ i : ι, d i := by
    have hc0 : (P x).coeff 0 = 0 := by
      rw [← MvPolynomial.constantCoeff_eq]; simp [P]
    have hd0 : d ≠ 0 := fun h ↦ MvPolynomial.mem_support_iff.mp hd (h ▸ hc0)
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra! hall; exact hd0 (Finsupp.ext hall)
    exact (Nat.pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have hP_ev (x : ∀ i : ι, ZMod (p ^ e i)) : ev (P x) = 1 - AddMonoidAlgebra.single x 1 := by
    simp only [ev, P, u, map_sub, map_one, map_prod, map_pow, MvPolynomial.eval₂Hom_X',
      sub_sub_cancel]
    simp_rw [AddMonoidAlgebra.single_pow, one_pow]
    congr 1
    rw [prod_single_one]
    congr 1
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [nsmul_eq_mul]
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hdeg (s : Finset (Fin N)) :
      ∀ d ∈ (∏ t ∈ s, P (g t)).support, s.card ≤ ∑ i : ι, d i := by
    induction s using Finset.induction with
    | empty => intro d _; exact Nat.zero_le _
    | insert a s ha ih =>
      intro d hd
      rw [Finset.prod_insert ha] at hd
      obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
      have h1 := hP_supp (g a) hd₁
      have h2 := ih d₂ hd₂
      rw [Finset.card_insert_of_notMem ha]
      simp only [FunLike.coe_add, Pi.add_apply, Finset.sum_add_distrib]
      omega
  let Q : MvPolynomial ι (ZMod p) := ∏ t : Fin N, P (g t)
  have hevQ : ev Q = 0 := by
    rw [Q.as_sum, map_sum]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hlt : ∑ i : ι, (p ^ e i - 1) < ∑ i : ι, d i :=
      hN.trans_le (by simpa [Q] using hdeg Finset.univ d hd)
    obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt hlt
    have hle : p ^ e i ≤ d i := by have := pow_pos hp.pos (e i); omega
    rw [MvPolynomial.eval₂Hom_monomial,
      Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Finset.prod_eq_zero (Finset.mem_univ i) (hu_pow i hle), mul_zero]
  have hprod0 : (∏ t : Fin N, (1 - AddMonoidAlgebra.single (g t) (1 : ZMod p))) = 0 := by
    simpa [Q, map_prod, hP_ev] using hevQ
  rw [prod_one_sub_single] at hprod0
  let evalZero : AddMonoidAlgebra (ZMod p) (∀ i : ι, ZMod (p ^ e i)) →+ ZMod p :=
    { toFun := fun f ↦ f.coeff 0, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have h0 : ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
      evalZero (AddMonoidAlgebra.single (∑ t ∈ S, g t) ((-1 : ZMod p) ^ S.card)) = 0 := by
    rw [← map_sum evalZero, hprod0, map_zero]
  have hpow : (Finset.univ : Finset (Fin N)).powerset = Finset.univ := by
    ext S; simp
  rw [hpow] at h0
  rw [Finset.sum_filter]
  refine (Finset.sum_congr rfl fun S _ ↦ ?_).trans h0
  change (if ∑ t ∈ S, g t = 0 then (-1 : ZMod p) ^ S.card else 0) =
    (Finsupp.single (∑ t ∈ S, g t) ((-1 : ZMod p) ^ S.card)) 0
  by_cases hS : ∑ t ∈ S, g t = 0
  · simp [hS]
  · simp [hS, Finsupp.single_eq_of_ne (Ne.symm hS)]

/-- **Olson's prime-power product formula**: for every prime $p$, finite index type $\iota$, and
exponent family $e : \iota \to \mathbb{N}$ (including zero exponents),
$D\bigl(\prod_{i \in \iota} \mathbb{Z}/p^{e_i}\mathbb{Z}\bigr) =
1 + \sum_{i \in \iota} (p^{e_i} - 1)$. -/
theorem davenportConstant_pi_zmod_prime_pow {p : ℕ} (hp : p.Prime)
    {ι : Type*} [Fintype ι] (e : ι → ℕ) :
    davenportConstant (∀ i : ι, ZMod (p ^ e i)) = 1 + ∑ i : ι, (p ^ e i - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : ∀ i : ι, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) hp.ne_zero⟩
  refine le_antisymm ?_ (one_add_sum_sub_one_le_davenportConstant_pi_zmod _)
  rw [davenportConstant_le_iff (by omega)]
  intro g hg
  have halt := sum_neg_one_pow_card_filter_sum_eq_zero hp e (by omega) g
  have hflt : (Finset.univ : Finset (Finset (Fin (1 + ∑ i : ι, (p ^ e i - 1))))).filter
      (fun S ↦ ∑ t ∈ S, g t = 0) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
    by_contra hne
    exact AddCommMonoid.isZeroSumFree_iff.mp hg S (Finset.ne_empty_iff_nonempty.mp hne) h0
  rw [hflt, Finset.sum_singleton, Finset.card_empty, pow_zero] at halt
  exact one_ne_zero halt

/-- Binary prime-power product formula: for any prime $p$ and $a, b \in \mathbb{N}$,
$D(\mathbb{Z}/p^a\mathbb{Z} \times \mathbb{Z}/p^b\mathbb{Z}) = 1 + (p^a - 1) + (p^b - 1)$. -/
theorem davenportConstant_zmod_prime_pow_prod {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    davenportConstant (ZMod (p ^ a) × ZMod (p ^ b)) = 1 + (p ^ a - 1) + (p ^ b - 1) := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  let e : Fin 2 → ℕ := ![a, b]
  have : ∀ i : Fin 2, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) hp.ne_zero⟩
  let eqv : ZMod (p ^ a) × ZMod (p ^ b) ≃+ ∀ i : Fin 2, ZMod (p ^ e i) :=
    { toFun := fun x ↦ Fin.cases x.1 (Fin.cases x.2 fun j ↦ j.elim0)
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ funext (Fin.cases rfl (Fin.cases rfl fun j ↦ j.elim0))
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ funext (Fin.cases rfl (Fin.cases rfl fun j ↦ j.elim0)) }
  rw [davenportConstant_congr eqv, davenportConstant_pi_zmod_prime_pow hp e, Fin.sum_univ_two]
  simp [e, add_assoc]

end AddCommGroup

namespace IsAddPGroup

private lemma exists_invariantFactors_eq_prime_pow {p : ℕ} (hp : p.Prime)
    {G : Type*} [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    ∃ f : Fin (TauCeti.AddCommGroup.invariantFactors G).length → ℕ,
      (∀ i, 0 < f i) ∧ ∀ i, (TauCeti.AddCommGroup.invariantFactors G)[i] = p ^ f i := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hcard⟩ := IsAddPGroup.iff_card.mp hG
  set d := TauCeti.AddCommGroup.invariantFactors G
  have hprod : d.prod = p ^ m := (TauCeti.AddCommGroup.prod_invariantFactors (A := G)).trans hcard
  have hdvd : ∀ i : Fin d.length, ∃ k : ℕ, d[i] = p ^ k := fun i ↦ by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (hprod ▸ List.dvd_prod (List.getElem_mem i.isLt))
    exact ⟨k, hk⟩
  choose f hf using hdvd
  refine ⟨f, fun i ↦ ?_, hf⟩
  have h1 : 1 < p ^ f i :=
    hf i ▸ TauCeti.AddCommGroup.one_lt_of_mem_invariantFactors (List.getElem_mem i.isLt)
  by_contra h0
  simp [Nat.eq_zero_of_not_pos h0] at h1

/-- **Olson's theorem for finite additive abelian $p$-groups**: if $p$ is prime and $G$ is a finite
additive abelian $p$-group (`IsAddPGroup p G`), then $D(G) = D^*(G)$. -/
theorem davenportConstant_eq_invariantFactorDavenportBound {p : ℕ} (hp : p.Prime)
    {G : Type*} [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    AddCommGroup.davenportConstant G = AddCommGroup.invariantFactorDavenportBound G := by
  obtain ⟨f, _, hf⟩ := exists_invariantFactors_eq_prime_pow hp hG
  obtain ⟨eG⟩ := TauCeti.AddCommGroup.nonempty_addEquiv_invariantFactors G
  have : ∀ i : Fin (TauCeti.AddCommGroup.invariantFactors G).length, NeZero (p ^ f i) :=
    fun i ↦ ⟨pow_ne_zero (f i) hp.ne_zero⟩
  let eG' : G ≃+ ∀ i : Fin (TauCeti.AddCommGroup.invariantFactors G).length, ZMod (p ^ f i) :=
    eG.trans (AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (hf i)).toAddEquiv)
  rw [AddCommGroup.davenportConstant_congr eG',
    AddCommGroup.davenportConstant_pi_zmod_prime_pow hp f,
    AddCommGroup.invariantFactorDavenportBound_def,
    AddCommGroup.list_sum_map_sub_one_eq_fin_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hf i]

/-- Intrinsic Ulm–Kaplansky formula for the invariant-factor bound of a finite additive abelian
$p$-group: for any $N \ge v_p(|G|)$,
$D^*(G) = 1 + \sum_{k=0}^{N-1} u_p(k, G)\,(p^{k+1} - 1)$. -/
theorem invariantFactorDavenportBound_eq_one_add_sum_ulmInvariant {p : ℕ} (hp : p.Prime)
    {G : Type*} [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) {N : ℕ}
    (hN : (Nat.card G).factorization p ≤ N) :
    AddCommGroup.invariantFactorDavenportBound G =
      1 + ∑ k ∈ Finset.range N, AddCommGroup.ulmInvariant G p k * (p ^ (k + 1) - 1) := by
  classical
  obtain ⟨f, hf_pos, hf⟩ := exists_invariantFactors_eq_prime_pow hp hG
  obtain ⟨eG⟩ := TauCeti.AddCommGroup.nonempty_addEquiv_invariantFactors G
  have : ∀ i : Fin (TauCeti.AddCommGroup.invariantFactors G).length, NeZero (p ^ f i) :=
    fun i ↦ ⟨pow_ne_zero (f i) hp.ne_zero⟩
  let eG' : G ≃+ ∀ i : Fin (TauCeti.AddCommGroup.invariantFactors G).length, ZMod (p ^ f i) :=
    eG.trans (AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (hf i)).toAddEquiv)
  have hval : (Nat.card G).factorization p =
      ∑ i : Fin (TauCeti.AddCommGroup.invariantFactors G).length, f i := by
    have hc : Nat.card G = ∏ i : Fin (TauCeti.AddCommGroup.invariantFactors G).length, p ^ f i := by
      rw [Nat.card_congr eG'.toEquiv, Nat.card_pi]; simp
    rw [hc, Nat.factorization_prod fun i _ ↦ NeZero.ne _, sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hp.factorization_pow, Finsupp.single_eq_same]
  have hulm (k : ℕ) : AddCommGroup.ulmInvariant G p k =
      ∑ i : Fin (TauCeti.AddCommGroup.invariantFactors G).length, if f i = k + 1 then 1 else 0 := by
    rw [AddCommGroup.ulmInvariant_congr eG' p k, AddCommGroup.ulmInvariant_pi _ hp k]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa using AddCommGroup.ulmInvariant_zmod_prime_pow hp hp (f i) k
  rw [AddCommGroup.invariantFactorDavenportBound_def,
    AddCommGroup.list_sum_map_sub_one_eq_fin_sum]
  congr 1
  simp_rw [hulm, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfi_le : f i ≤ N :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (hval ▸ hN)
  obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_succ_of_ne_zero (hf_pos i).ne'
  rw [Finset.sum_eq_single k₀]
  · simp only [hk₀, Nat.succ_eq_add_one, ↓reduceIte, one_mul]
    rw [hf i, hk₀]
  · intro k _ hne; simp [show f i ≠ k + 1 by omega]
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem

/-- **Intrinsic Ulm–Kaplansky formula for Davenport's constant of a finite abelian $p$-group**:
for any prime $p$, finite additive abelian $p$-group $G$, and $N \ge v_p(|G|)$,
$D(G) = 1 + \sum_{k=0}^{N-1} u_p(k, G)\,(p^{k+1} - 1)$. -/
theorem davenportConstant_eq_one_add_sum_ulmInvariant {p : ℕ} (hp : p.Prime)
    {G : Type*} [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) {N : ℕ}
    (hN : (Nat.card G).factorization p ≤ N) :
    AddCommGroup.davenportConstant G =
      1 + ∑ k ∈ Finset.range N, AddCommGroup.ulmInvariant G p k * (p ^ (k + 1) - 1) :=
  (hG.davenportConstant_eq_invariantFactorDavenportBound hp).trans
    (hG.invariantFactorDavenportBound_eq_one_add_sum_ulmInvariant hp hN)

end IsAddPGroup

namespace IsPGroup

/-- Multiplicative counterpart of Olson's theorem: for any prime $p$ and finite multiplicative
commutative $p$-group $G$, $D(G) = D^*(G)$. -/
theorem davenportConstant_eq_invariantFactorDavenportBound {p : ℕ} (hp : p.Prime)
    {G : Type*} [CommGroup G] [Finite G] (hG : IsPGroup p G) :
    CommGroup.davenportConstant G = CommGroup.invariantFactorDavenportBound G := by
  have hAdd : IsAddPGroup p (Additive G) := hG
  rw [CommGroup.davenportConstant_def, CommGroup.invariantFactorDavenportBound_def]
  exact hAdd.davenportConstant_eq_invariantFactorDavenportBound hp

end IsPGroup

/-! ### 3. Extremal cyclicity characterization and the three-quarters non-cyclic bound -/

namespace AddCommGroup

private lemma isAddCyclic_pi_zmod_of_injective_prime {ι : Type*} [Finite ι] {p e : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    IsAddCyclic (∀ i : ι, ZMod (p i ^ e i)) := by
  classical
  let _ := Fintype.ofFinite ι
  suffices ∀ s : Finset ι,
      Nonempty ((∀ i : {i : ι // i ∈ s}, ZMod (p i.val ^ e i.val)) ≃+ ZMod (∏ i ∈ s, p i ^ e i)) by
    obtain ⟨eqv⟩ := this Finset.univ
    let ueqv : (∀ i : ι, ZMod (p i ^ e i)) ≃+ ∀ i : {i : ι // i ∈ (Finset.univ : Finset ι)},
        ZMod (p i.val ^ e i.val) :=
      { toFun := fun f i ↦ f i.val
        invFun := fun g i ↦ g ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    exact (ueqv.trans eqv).isAddCyclic.mpr inferInstance
  intro s
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨{
      toFun := fun _ ↦ 0
      invFun := fun _ i ↦ (Finset.notMem_empty i.val i.property).elim
      left_inv := fun f ↦ funext fun i ↦ (Finset.notMem_empty i.val i.property).elim
      right_inv := fun x ↦ Subsingleton.elim _ x
      map_add' := fun _ _ ↦ rfl }⟩
  | insert a s ha ih =>
    obtain ⟨es⟩ := ih
    let split : (∀ i : {i : ι // i ∈ insert a s}, ZMod (p i.val ^ e i.val)) ≃+
        ZMod (p a ^ e a) × ∀ i : {i : ι // i ∈ s}, ZMod (p i.val ^ e i.val) :=
      { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
          fun i ↦ f ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
        invFun := fun q i ↦ if hia : i.val = a then ZMod.ringEquivCongr (by rw [hia]) q.1
          else q.2 ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left hia⟩
        left_inv := fun f ↦ funext fun ⟨val, prop⟩ ↦ by
          dsimp only; split_ifs with hia
          · subst hia; simp
          · rfl
        right_inv := fun ⟨qa, qs⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by
          have hne : i.val ≠ a := fun h ↦ ha (h ▸ i.property)
          simp [hne])
        map_add' := fun _ _ ↦ rfl }
    have hcop : (p a ^ e a).Coprime (∏ i ∈ s, p i ^ e i) :=
      Nat.Coprime.prod_right fun i hi ↦ by
        have hne : p a ≠ p i := hinj.ne (fun h ↦ ha (h ▸ hi))
        exact (((hp a).coprime_iff_not_dvd.mpr fun hdvd ↦
          hne ((Nat.prime_dvd_prime_iff_eq (hp a) (hp i)).mp hdvd))).pow (e a) (e i)
    have hprod_ins : (∏ i ∈ insert a s, p i ^ e i) = p a ^ e a * ∏ i ∈ s, p i ^ e i :=
      Finset.prod_insert ha
    exact ⟨split.trans <| ((AddEquiv.refl _).prodCongr es).trans <|
      (ZMod.chineseRemainder hcop).symm.toAddEquiv.trans <|
        (ZMod.ringEquivCongr hprod_ins.symm).toAddEquiv⟩

/-- **Three-quarters non-cyclic bound**: if a finite additive abelian group $G$ is not cyclic,
then $4\,D(G) \le 3\,|G|$. -/
theorem four_mul_davenportConstant_le_three_mul_card_of_not_isAddCyclic
    {G : Type*} [AddCommGroup G] [Finite G] (hnc : ¬ IsAddCyclic G) :
    4 * davenportConstant G ≤ 3 * Nat.card G := by
  classical
  obtain ⟨ι, p, e, _, hp, he, ⟨iso⟩⟩ := exists_pi_zmod_prime_pow_pos_addEquiv G
  have : ∀ t : ι, NeZero (p t ^ e t) := fun t ↦ ⟨pow_ne_zero (e t) (hp t).ne_zero⟩
  have hninj : ¬ Function.Injective p := fun hinj ↦
    hnc (iso.isAddCyclic.mpr (isAddCyclic_pi_zmod_of_injective_prime hp hinj))
  rw [Function.Injective] at hninj
  push Not at hninj
  obtain ⟨i, j, hpij, hij⟩ := hninj
  set q := p i
  have hq : q.Prime := hp i
  have : NeZero (q ^ e i) := ⟨pow_ne_zero (e i) hq.ne_zero⟩
  have : NeZero (q ^ e j) := ⟨pow_ne_zero (e j) hq.ne_zero⟩
  let ej : ZMod (p j ^ e j) ≃+ ZMod (q ^ e j) :=
    (ZMod.ringEquivCongr (by rw [← hpij])).toAddEquiv
  let K := ∀ t : {t : ι // t ≠ i ∧ t ≠ j}, ZMod (p t.val ^ e t.val)
  let decomp : (∀ t : ι, ZMod (p t ^ e t)) ≃+ (ZMod (q ^ e i) × ZMod (q ^ e j)) × K :=
    { toFun := fun f ↦ ((f i, ej (f j)), fun t ↦ f t.val)
      invFun := fun ⟨⟨xi, xj⟩, fk⟩ t ↦
        if hti : t = i then ZMod.ringEquivCongr (by rw [hti]) xi
        else if htj : t = j then ZMod.ringEquivCongr (by rw [htj]) (ej.symm xj)
        else fk ⟨t, hti, htj⟩
      left_inv := fun f ↦ funext fun t ↦ by
        dsimp only
        by_cases hti : t = i
        · subst hti; simp
        · by_cases htj : t = j
          · subst htj; simp [hij.symm]
          · simp [hti, htj]
      right_inv := fun ⟨⟨xi, xj⟩, fk⟩ ↦ Prod.ext
        (Prod.ext (by simp) (by simp [hij.symm]))
        (funext fun t ↦ by simp [t.property.1, t.property.2])
      map_add' := fun _ _ ↦ Prod.ext (Prod.ext rfl (map_add ej _ _)) rfl }
  let A := ZMod (q ^ e i) × ZMod (q ^ e j)
  have hx2 : 2 ≤ q ^ e i := le_trans hq.two_le (Nat.le_self_pow (he i).ne' q)
  have hy2 : 2 ≤ q ^ e j := le_trans hq.two_le (Nat.le_self_pow (he j).ne' q)
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hx2
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hy2
  have hA_bound : 4 * davenportConstant A ≤ 3 * Nat.card A := by
    rw [davenportConstant_zmod_prime_pow_prod hq (e i) (e j), Nat.card_prod, Nat.card_zmod,
      Nat.card_zmod, hu, hv]
    have hsub1 : 2 + u - 1 = 1 + u := by omega
    have hsub2 : 2 + v - 1 = 1 + v := by omega
    rw [hsub1, hsub2]
    nlinarith
  have hG_le : davenportConstant G ≤ davenportConstant A * Nat.card K := by
    rw [davenportConstant_congr (iso.trans decomp)]
    exact (davenportConstant_prod_le_mul A K).trans
      (Nat.mul_le_mul_left _ (davenportConstant_le_card K))
  have hcard : Nat.card G = Nat.card A * Nat.card K := by
    rw [Nat.card_congr (iso.trans decomp).toEquiv, Nat.card_prod]
  calc 4 * davenportConstant G
      ≤ 4 * (davenportConstant A * Nat.card K) := Nat.mul_le_mul_left 4 hG_le
    _ = (4 * davenportConstant A) * Nat.card K := (mul_assoc _ _ _).symm
    _ ≤ (3 * Nat.card A) * Nat.card K := Nat.mul_le_mul_right _ hA_bound
    _ = 3 * Nat.card G := by rw [mul_assoc, hcard]

/-- **Extremal cyclicity characterization**: for every finite additive abelian group $G$,
$D(G) = |G|$ if and only if $G$ is cyclic. -/
theorem davenportConstant_eq_card_iff_isAddCyclic {G : Type*} [AddCommGroup G] [Finite G] :
    davenportConstant G = Nat.card G ↔ IsAddCyclic G := by
  refine ⟨fun heq ↦ ?_, fun hcyc ↦ @IsAddCyclic.davenportConstant_eq_card G _ _ hcyc⟩
  by_contra hnc
  have hgap := four_mul_davenportConstant_le_three_mul_card_of_not_isAddCyclic hnc
  have hpos : 0 < Nat.card G := Nat.card_pos
  omega

/-- Exact evaluation on the Klein four-group:
$D(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}) = 3$. -/
@[simp]
theorem davenportConstant_zmod_two_prod_zmod_two :
    davenportConstant (ZMod 2 × ZMod 2) = 3 := by
  simpa using davenportConstant_zmod_prime_pow_prod Nat.prime_two 1 1

/-- The Klein four-group $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ is not cyclic. -/
theorem not_isAddCyclic_zmod_two_prod_zmod_two : ¬ IsAddCyclic (ZMod 2 × ZMod 2) := by
  rw [← davenportConstant_eq_card_iff_isAddCyclic, davenportConstant_zmod_two_prod_zmod_two]
  simp

/-- Sharpness witness for the three-quarters non-cyclic bound on the Klein four-group:
$4\,D(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}) =
3\,|\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}|$. -/
theorem four_mul_davenportConstant_zmod_two_prod_zmod_two :
    4 * davenportConstant (ZMod 2 × ZMod 2) = 3 * Nat.card (ZMod 2 × ZMod 2) := by
  rw [davenportConstant_zmod_two_prod_zmod_two, Nat.card_prod, Nat.card_zmod]

end AddCommGroup

namespace CommGroup

/-- **Three-quarters non-cyclic bound** for finite multiplicative commutative groups:
if $G$ is not cyclic, then $4\,D(G) \le 3\,|G|$. -/
theorem four_mul_davenportConstant_le_three_mul_card_of_not_isCyclic
    {G : Type*} [CommGroup G] [Finite G] (hnc : ¬ IsCyclic G) :
    4 * davenportConstant G ≤ 3 * Nat.card G := by
  rw [davenportConstant_def, ← Nat.card_congr Additive.toMul]
  exact AddCommGroup.four_mul_davenportConstant_le_three_mul_card_of_not_isAddCyclic
    (isAddCyclic_additive_iff.not.mpr hnc)

/-- **Extremal cyclicity characterization** for finite multiplicative commutative groups:
$D(G) = |G|$ if and only if $G$ is cyclic. -/
theorem davenportConstant_eq_card_iff_isCyclic {G : Type*} [CommGroup G] [Finite G] :
    davenportConstant G = Nat.card G ↔ IsCyclic G := by
  rw [davenportConstant_def, ← Nat.card_congr Additive.toMul,
    AddCommGroup.davenportConstant_eq_card_iff_isAddCyclic, isAddCyclic_additive_iff]

end CommGroup

end

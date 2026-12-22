module

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.NumberTheory.ModularForms.EtaQuotient.Dissection
public import PaperLib.NumberTheory.QSeries.JacobiThetaZ
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Generalized Frobenius Partitions and Andrews' Constant-Term Identity

This module formalizes $k$-colored generalized Frobenius partitions following Andrews (1984):

1. **Combinatorial model (`Combinatorics.GeneralizedFrobeniusPartition`, `cphi`, `CPhi`)**:
   A $k$-colored generalized Frobenius partition of $n$ is a two-rowed array of distinct colored
   nonnegative integers in $\mathbb{N} \times \mathrm{Fin}\,k$ with equal row lengths
   $r = |\text{top}| = |\text{bot}|$ and weight $r + \sum a + \sum b = n$. We prove finiteness
   (`Fintype`), an explicit equivalence `GeneralizedFrobeniusPartition.equivArray` with strictly
   decreasing lexicographically ordered row lists `GeneralizedFrobeniusArray`, and base values
   (`cphi_zero_left`, `cphi_zero_right`).
2. **Andrews' constant-term identity (`PowerSeries.jSeries`,
   `PowerSeries.CPhi_eq_constantTermZ_jSeries_pow`)**:
   Defining $J(z, q) := f_1(q)^{-1} \Theta(z, q) =
   \prod_{m=1}^\infty (1 + z q^m)(1 + z^{-1} q^{m-1})$,
   we prove the truncated and infinite product expansions of $J(z, q)$ and establish Andrews'
   constant-term formula $\mathrm{C}\Phi_k(q) = \mathrm{CT}_z\bigl(J(z, q)^k\bigr)$ over every
   commutative ring $R$, together with its row-generating product form
   `PowerSeries.CPhi_eq_constantTermZ_rowGenFun`.
3. **One-color specialization (`PowerSeries.CPhi_one_eq_partitionSeries`)**:
   Setting $k = 1$ yields $\mathrm{C}\Phi_1(q) = \sum_{n \ge 0} p(n) q^n$ and $c\phi_1(n) = p(n)$.

## Main declarations

* `Combinatorics.GeneralizedFrobeniusPartition`, `Combinatorics.GeneralizedFrobeniusArray`,
  `Combinatorics.GeneralizedFrobeniusPartition.equivArray`, `Combinatorics.cphi`,
  `PowerSeries.CPhi`.
* `PowerSeries.jSeries`, `PowerSeries.pentagonalSeries_mul_jSeries_eq_thetaZ`,
  `PowerSeries.jSeries_eq_prod_trunc`, `PowerSeries.jSeries_eq_tprod`.
* `PowerSeries.CPhi_eq_constantTermZ_jSeries_pow`, `PowerSeries.rowGenFun`,
  `PowerSeries.CPhi_eq_constantTermZ_rowGenFun`.
* `PowerSeries.CPhi_one_eq_partitionSeries`, `PowerSeries.cphi_one_eq_card_partition`.

## References

* Manjil P. Saikia, *Generalized Frobenius Partitions Modulo Powers of $2$*, arXiv:2609.11813
  (2026) (source licensed under CC0 1.0).
-/

public section

open scoped PowerSeries.WithPiTopology

namespace Combinatorics

/-- A $k$-colored generalized Frobenius partition of $n$: two finite sets `top` and `bot` of
distinct colored nonnegative integers `ℕ × Fin k` of equal cardinality `r` such that
`r + ∑ p ∈ top, p.1 + ∑ p ∈ bot, p.1 = n`. -/
structure GeneralizedFrobeniusPartition (k n : ℕ) where
  /-- Distinct colored entries in the top row. -/
  top : Finset (ℕ × Fin k)
  /-- Distinct colored entries in the bottom row. -/
  bot : Finset (ℕ × Fin k)
  card_eq : top.card = bot.card
  sum_eq : top.card + ∑ p ∈ top, p.1 + ∑ p ∈ bot, p.1 = n

namespace GeneralizedFrobeniusPartition

@[ext] theorem ext {k n : ℕ} {a b : GeneralizedFrobeniusPartition k n}
    (htop : a.top = b.top) (hbot : a.bot = b.bot) : a = b := by
  cases a; cases b; simp only at htop hbot; subst htop hbot; rfl

lemma fst_lt_of_mem_top {k n : ℕ} (p : GeneralizedFrobeniusPartition k n) {x : ℕ × Fin k}
    (hx : x ∈ p.top) : x.1 < n := by
  have hcard : 1 ≤ p.top.card := Finset.card_pos.mpr ⟨x, hx⟩
  have hle : x.1 ≤ ∑ q ∈ p.top, q.1 := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
  have hsum := p.sum_eq
  omega

lemma fst_lt_of_mem_bot {k n : ℕ} (p : GeneralizedFrobeniusPartition k n) {x : ℕ × Fin k}
    (hx : x ∈ p.bot) : x.1 < n := by
  have hcard : 1 ≤ p.top.card := p.card_eq ▸ Finset.card_pos.mpr ⟨x, hx⟩
  have hle : x.1 ≤ ∑ q ∈ p.bot, q.1 := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
  have hsum := p.sum_eq
  omega

lemma top_subset_range {k n N : ℕ} (hN : n ≤ N) (p : GeneralizedFrobeniusPartition k n) :
    p.top ⊆ Finset.range N ×ˢ (Finset.univ : Finset (Fin k)) := by
  intro x hx
  rw [Finset.mem_product, Finset.mem_range]
  exact ⟨(p.fst_lt_of_mem_top hx).trans_le hN, Finset.mem_univ _⟩

lemma bot_subset_range {k n N : ℕ} (hN : n ≤ N) (p : GeneralizedFrobeniusPartition k n) :
    p.bot ⊆ Finset.range N ×ˢ (Finset.univ : Finset (Fin k)) := by
  intro x hx
  rw [Finset.mem_product, Finset.mem_range]
  exact ⟨(p.fst_lt_of_mem_bot hx).trans_le hN, Finset.mem_univ _⟩

instance (k n : ℕ) : Fintype (GeneralizedFrobeniusPartition k n) :=
  Fintype.ofEquiv
    { ab : (Finset.range n ×ˢ (Finset.univ : Finset (Fin k))).powerset ×
        (Finset.range n ×ˢ (Finset.univ : Finset (Fin k))).powerset //
      ab.1.val.card = ab.2.val.card ∧
        ab.1.val.card + ∑ p ∈ ab.1.val, p.1 + ∑ p ∈ ab.2.val, p.1 = n }
    { toFun := fun ab ↦ ⟨ab.val.1.val, ab.val.2.val, ab.property.1, ab.property.2⟩
      invFun := fun p ↦
        ⟨(⟨p.top, Finset.mem_powerset.mpr (p.top_subset_range le_rfl)⟩,
          ⟨p.bot, Finset.mem_powerset.mpr (p.bot_subset_range le_rfl)⟩),
         ⟨p.card_eq, p.sum_eq⟩⟩
      left_inv := fun ab ↦ by rcases ab with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩; rfl
      right_inv := fun p ↦ by ext <;> rfl }

end GeneralizedFrobeniusPartition

/-- A $k$-colored generalized Frobenius partition presented explicitly as a two-rowed array of
strictly decreasing colored integers in lexicographic order `ℕ ×ₗ Fin k`. -/
structure GeneralizedFrobeniusArray (k n : ℕ) where
  /-- Strictly decreasing colored entries in the top row. -/
  topRow : List (ℕ ×ₗ Fin k)
  /-- Strictly decreasing colored entries in the bottom row. -/
  botRow : List (ℕ ×ₗ Fin k)
  top_sorted : topRow.SortedGT
  bot_sorted : botRow.SortedGT
  length_eq : topRow.length = botRow.length
  sum_eq : topRow.length + (topRow.map fun p ↦ (ofLex p).1).sum +
    (botRow.map fun p ↦ (ofLex p).1).sum = n

namespace GeneralizedFrobeniusArray

@[ext] theorem ext {k n : ℕ} {a b : GeneralizedFrobeniusArray k n}
    (htop : a.topRow = b.topRow) (hbot : a.botRow = b.botRow) : a = b := by
  cases a; cases b; simp only at htop hbot; subst htop hbot; rfl

end GeneralizedFrobeniusArray

private lemma sortedGT_nodup {α : Type*} [LinearOrder α] {l : List α} (hl : l.SortedGT) :
    l.Nodup :=
  hl.pairwise.imp (fun h ↦ ne_of_gt h)

private lemma list_map_sum_eq_toFinset_sum {α : Type*} [DecidableEq α] [LinearOrder α]
    {l : List α} (hl : l.SortedGT) (f : α → ℕ) :
    ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  classical
  have hnd := sortedGT_nodup hl
  induction l with
  | nil => simp
  | cons a t ih =>
    have hcons : (a :: t).Nodup := hnd
    rw [List.nodup_cons] at hcons
    have ht_sorted : t.SortedGT := List.sortedGT_iff_pairwise.mpr (hl.pairwise.of_cons)
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hcons.1), List.map_cons,
      List.sum_cons, ih ht_sorted hcons.2]

/-- Equivalence between `GeneralizedFrobeniusPartition k n` and strictly decreasing two-rowed
arrays `GeneralizedFrobeniusArray k n`. -/
def GeneralizedFrobeniusPartition.equivArray (k n : ℕ) :
    GeneralizedFrobeniusPartition k n ≃ GeneralizedFrobeniusArray k n where
  toFun p :=
    { topRow := (p.top.image toLex).sort (· ≥ ·)
      botRow := (p.bot.image toLex).sort (· ≥ ·)
      top_sorted := (p.top.image toLex).sortedGT_sort
      bot_sorted := (p.bot.image toLex).sortedGT_sort
      length_eq := by
        rw [Finset.length_sort, Finset.length_sort,
          Finset.card_image_of_injective _ toLex.injective,
          Finset.card_image_of_injective _ toLex.injective, p.card_eq]
      sum_eq := by
        have hlen : ((p.top.image toLex).sort (· ≥ ·)).length = p.top.card := by
          rw [Finset.length_sort, Finset.card_image_of_injective _ toLex.injective]
        have hsum_top : (((p.top.image toLex).sort (· ≥ ·)).map fun q ↦ (ofLex q).1).sum =
            ∑ q ∈ p.top, q.1 := by
          have hs := ((p.top.image toLex).sortedGT_sort)
          rw [← list_map_sum_eq_toFinset_sum hs (fun q ↦ (ofLex q).1)]
          have hset : ((p.top.image toLex).sort (· ≥ ·)).toFinset = p.top.image toLex := by
            ext x; simp
          rw [hset, Finset.sum_image (fun a _ b _ h ↦ toLex.injective h)]
          simp
        have hsum_bot : (((p.bot.image toLex).sort (· ≥ ·)).map fun q ↦ (ofLex q).1).sum =
            ∑ q ∈ p.bot, q.1 := by
          have hs := ((p.bot.image toLex).sortedGT_sort)
          rw [← list_map_sum_eq_toFinset_sum hs (fun q ↦ (ofLex q).1)]
          have hset : ((p.bot.image toLex).sort (· ≥ ·)).toFinset = p.bot.image toLex := by
            ext x; simp
          rw [hset, Finset.sum_image (fun a _ b _ h ↦ toLex.injective h)]
          simp
        rw [hlen, hsum_top, hsum_bot, p.sum_eq] }
  invFun a :=
    { top := a.topRow.toFinset.image ofLex
      bot := a.botRow.toFinset.image ofLex
      card_eq := by
        rw [Finset.card_image_of_injective _ ofLex.injective,
          Finset.card_image_of_injective _ ofLex.injective,
          List.toFinset_card_of_nodup (sortedGT_nodup a.top_sorted),
          List.toFinset_card_of_nodup (sortedGT_nodup a.bot_sorted), a.length_eq]
      sum_eq := by
        have hlen : (a.topRow.toFinset.image ofLex).card = a.topRow.length := by
          rw [Finset.card_image_of_injective _ ofLex.injective,
            List.toFinset_card_of_nodup (sortedGT_nodup a.top_sorted)]
        have htop : ∑ q ∈ a.topRow.toFinset.image ofLex, q.1 =
            (a.topRow.map fun q ↦ (ofLex q).1).sum := by
          rw [Finset.sum_image (fun x _ y _ h ↦ ofLex.injective h),
            list_map_sum_eq_toFinset_sum a.top_sorted]
        have hbot : ∑ q ∈ a.botRow.toFinset.image ofLex, q.1 =
            (a.botRow.map fun q ↦ (ofLex q).1).sum := by
          rw [Finset.sum_image (fun x _ y _ h ↦ ofLex.injective h),
            list_map_sum_eq_toFinset_sum a.bot_sorted]
        rw [hlen, htop, hbot, a.sum_eq] }
  left_inv p := by
    ext x
    · simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_sort]
      exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hyx⟩ ↦ by subst hy hyx; simpa using hz,
        fun hx ↦ ⟨toLex x, ⟨x, hx, rfl⟩, rfl⟩⟩
    · simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_sort]
      exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hyx⟩ ↦ by subst hy hyx; simpa using hz,
        fun hx ↦ ⟨toLex x, ⟨x, hx, rfl⟩, rfl⟩⟩
  right_inv a := by
    apply GeneralizedFrobeniusArray.ext
    · refine List.SortedGT.eq_of_mem_iff
        ((a.topRow.toFinset.image ofLex).image toLex).sortedGT_sort a.top_sorted ?_
      intro x
      simp only [Finset.mem_sort, Finset.mem_image, List.mem_toFinset]
      exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hyx⟩ ↦ by subst hy hyx; simpa using hz,
        fun hx ↦ ⟨ofLex x, ⟨x, hx, rfl⟩, rfl⟩⟩
    · refine List.SortedGT.eq_of_mem_iff
        ((a.botRow.toFinset.image ofLex).image toLex).sortedGT_sort a.bot_sorted ?_
      intro x
      simp only [Finset.mem_sort, Finset.mem_image, List.mem_toFinset]
      exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hyx⟩ ↦ by subst hy hyx; simpa using hz,
        fun hx ↦ ⟨ofLex x, ⟨x, hx, rfl⟩, rfl⟩⟩

/-- Number $c\phi_k(n)$ of $k$-colored generalized Frobenius partitions of $n$. -/
@[expose] def cphi (k n : ℕ) : ℕ :=
  Fintype.card (GeneralizedFrobeniusPartition k n)

lemma cphi_def (k n : ℕ) : cphi k n = Fintype.card (GeneralizedFrobeniusPartition k n) := rfl

/-- When $n = 0$, only the empty array exists, so $c\phi_k(0) = 1$. -/
@[simp] theorem cphi_zero_right (k : ℕ) : cphi k 0 = 1 := by
  rw [cphi_def, Fintype.card_eq_one_iff]
  refine ⟨⟨∅, ∅, rfl, rfl⟩, fun p ↦ ?_⟩
  have hcard : p.top.card = 0 := by have h := p.sum_eq; omega
  have hcard' : p.bot.card = 0 := p.card_eq ▸ hcard
  ext x <;> simp [Finset.card_eq_zero.mp hcard, Finset.card_eq_zero.mp hcard']

/-- With zero colors, only $n = 0$ admits a partition: $c\phi_0(n) = [n = 0]$. -/
@[simp] theorem cphi_zero_left (n : ℕ) : cphi 0 n = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; exact cphi_zero_right 0
  · rw [cphi_def, Fintype.card_eq_zero_iff]
    exact ⟨fun p ↦ by
      have ht : p.top = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x.2
      have hb : p.bot = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x.2
      have hsum := p.sum_eq
      simp [ht, hb] at hsum
      exact hn hsum.symm⟩

private lemma cphi_eq_sum_powerset (k n N : ℕ) (hN : n ≤ N) :
    (cphi k n : ℕ) =
      ∑ top ∈ (Finset.range N ×ˢ (Finset.univ : Finset (Fin k))).powerset,
        ∑ bot ∈ (Finset.range N ×ˢ (Finset.univ : Finset (Fin k))).powerset,
          if top.card = bot.card ∧ top.card + ∑ p ∈ top, p.1 + ∑ p ∈ bot, p.1 = n
          then 1 else 0 := by
  set U := (Finset.range N ×ˢ (Finset.univ : Finset (Fin k))).powerset
  let e : GeneralizedFrobeniusPartition k n ≃
      { ab : ↑U × ↑U // ab.1.val.card = ab.2.val.card ∧
        ab.1.val.card + ∑ p ∈ ab.1.val, p.1 + ∑ p ∈ ab.2.val, p.1 = n } :=
    { toFun := fun p ↦
        ⟨(⟨p.top, Finset.mem_powerset.mpr (p.top_subset_range hN)⟩,
          ⟨p.bot, Finset.mem_powerset.mpr (p.bot_subset_range hN)⟩),
         ⟨p.card_eq, p.sum_eq⟩⟩
      invFun := fun ab ↦ ⟨ab.val.1.val, ab.val.2.val, ab.property.1, ab.property.2⟩
      left_inv := fun p ↦ by ext <;> rfl
      right_inv := fun ab ↦ by rcases ab with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩; rfl }
  rw [cphi_def, Fintype.card_congr e, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type]
  dsimp only
  rw [Finset.univ_eq_attach]
  have hinner : ∀ a : ↑U, (∑ b ∈ U.attach,
      if a.val.card = b.val.card ∧
          a.val.card + ∑ p ∈ a.val, p.1 + ∑ p ∈ b.val, p.1 = n then 1 else 0) =
      ∑ b ∈ U, if a.val.card = b.card ∧ a.val.card + ∑ p ∈ a.val, p.1 + ∑ p ∈ b, p.1 = n
        then 1 else 0 := fun a ↦
    Finset.sum_attach U (fun b ↦
      if a.val.card = b.card ∧ a.val.card + ∑ p ∈ a.val, p.1 + ∑ p ∈ b, p.1 = n then 1 else 0)
  rw [Finset.sum_congr rfl fun a _ ↦ hinner a]
  exact Finset.sum_attach U (fun a ↦ ∑ b ∈ U,
    if a.card = b.card ∧ a.card + ∑ p ∈ a, p.1 + ∑ p ∈ b, p.1 = n then 1 else 0)

end Combinatorics

namespace PowerSeries

open Combinatorics _root_.PaperLib.PowerSeries

/-- Generating series $\mathrm{C}\Phi_k(q) = \sum_{n \ge 0} c\phi_k(n) q^n \in R[\![q]\!]$. -/
@[expose] noncomputable def CPhi (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  mk fun n ↦ (cphi k n : R)

lemma CPhi_def (R : Type*) [Semiring R] (k : ℕ) :
    CPhi R k = mk fun n ↦ (cphi k n : R) := rfl

@[simp, grind =] lemma coeff_CPhi (R : Type*) [Semiring R] (k n : ℕ) :
    coeff n (CPhi R k) = (cphi k n : R) := coeff_mk n _

@[simp, grind =] lemma constantCoeff_CPhi (R : Type*) [Semiring R] (k : ℕ) :
    constantCoeff (CPhi R k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_CPhi, cphi_zero_right, Nat.cast_one]

@[simp] lemma CPhi_zero (R : Type*) [Semiring R] : CPhi R 0 = 1 := by
  ext n; rw [coeff_CPhi, cphi_zero_left, coeff_one]
  split_ifs <;> simp

lemma map_CPhi {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (k : ℕ) :
    map φ (CPhi R k) = CPhi S k := by
  ext n; simp

/-- Andrews' bilateral $J$-series
$J(z, q) := f_1(q)^{-1} \Theta(z, q) \in R[z, z^{-1}][\![q]\!]$. -/
@[expose] noncomputable def jSeries (R : Type*) [CommRing R] : (LaurentPolynomial R)⟦X⟧ :=
  map LaurentPolynomial.C (invEtaFactor R 1) * thetaZ R

lemma jSeries_def (R : Type*) [CommRing R] :
    jSeries R = map LaurentPolynomial.C (invEtaFactor R 1) * thetaZ R := rfl

lemma map_jSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map (AddMonoidAlgebra.mapRingHom ℤ φ) (jSeries R) = jSeries S := by
  rw [jSeries_def, jSeries_def, map_mul, map_thetaZ]
  congr 1
  ext n a
  rw [coeff_map, coeff_map, coeff_map, AddMonoidAlgebra.coeff_mapRingHom]
  change φ ((LaurentPolynomial.C (coeff n (invEtaFactor R 1))).coeff a) =
    (LaurentPolynomial.C (coeff n (invEtaFactor S 1))).coeff a
  change φ ((AddMonoidAlgebra.single (0 : ℤ) (coeff n (invEtaFactor R 1))).coeff a) =
    (AddMonoidAlgebra.single (0 : ℤ) (coeff n (invEtaFactor S 1))).coeff a
  rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · rw [← coeff_map, map_invEtaFactor]
  · simp

/-- Relation $f_1(q) J(z, q) = \Theta(z, q)$. -/
theorem pentagonalSeries_mul_jSeries_eq_thetaZ (R : Type*) [CommRing R] :
    map LaurentPolynomial.C (pentagonalSeries R) * jSeries R = thetaZ R := by
  rw [jSeries_def, ← mul_assoc, ← map_mul, ← etaFactor_one (R := R), etaFactor_mul_invEtaFactor,
    map_one, one_mul]

private lemma X_pow_dvd_pow_sub_pow {A : Type*} [CommRing A] {n : ℕ} {a b : A⟦X⟧}
    (h : (X : A⟦X⟧) ^ (n + 1) ∣ a - b) (k : ℕ) :
    (X : A⟦X⟧) ^ (n + 1) ∣ a ^ k - b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ a k, pow_succ b k,
      show a ^ k * a - b ^ k * b = (a ^ k - b ^ k) * a + b ^ k * (a - b) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right h _)

private lemma X_pow_dvd_jSeries_sub_trunc {R : Type*} [CommRing R] {n N : ℕ}
    (hN : 2 * n + 2 ≤ N) :
    (X : (LaurentPolynomial R)⟦X⟧) ^ (n + 1) ∣
      jSeries R -
        (∏ i ∈ Finset.range N,
            (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1))) *
          (∏ i ∈ Finset.range N,
            (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i)) := by
  set E : (LaurentPolynomial R)⟦X⟧ :=
    ∏ i ∈ Finset.range N, (1 - (X : (LaurentPolynomial R)⟦X⟧) ^ (i + 1))
  set P1 : (LaurentPolynomial R)⟦X⟧ :=
    ∏ i ∈ Finset.range N, (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1))
  set P2 : (LaurentPolynomial R)⟦X⟧ :=
    ∏ i ∈ Finset.range N, (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i)
  have htheta : (X : (LaurentPolynomial R)⟦X⟧) ^ (n + 1) ∣ thetaZ R - E * P1 * P2 := by
    rw [X_pow_dvd_iff]; intro k hk
    rw [map_sub, sub_eq_zero]
    exact thetaZ_eq_prod_trunc (by omega : 2 * k + 2 ≤ N)
  have hE : (X : (LaurentPolynomial R)⟦X⟧) ^ (n + 1) ∣
      map LaurentPolynomial.C (pentagonalSeries R) - E := by
    rw [X_pow_dvd_iff]; intro k hk
    rw [map_sub, sub_eq_zero, coeff_map]
    let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
    have hcoeff : coeff k (pentagonalSeries R) = coeff k
        (∏ i ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (i + 1))) := by
      rw [← WithPiTopology.tprod_one_sub_X_pow R,
        (hasProd_one_sub_pow_succ (constantCoeff_X (R := R))).tprod_eq, coeff_mk]
      refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
        (Finset.range_mono (by omega : k ≤ N)) fun i hi ↦ ?_).symm
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega : k + 1 ≤ i + 1))
    rw [hcoeff]
    change LaurentPolynomial.C (coeff k (∏ i ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (i + 1)))) = _
    rw [← coeff_map]
    simp [E]
  have hinv : (X : (LaurentPolynomial R)⟦X⟧) ^ (n + 1) ∣
      map LaurentPolynomial.C (invEtaFactor R 1) * E - 1 := by
    have hmul : map LaurentPolynomial.C (invEtaFactor R 1) *
        map LaurentPolynomial.C (pentagonalSeries R) = 1 := by
      rw [← map_mul, ← etaFactor_one (R := R), invEtaFactor_mul_etaFactor, map_one]
    rw [show map LaurentPolynomial.C (invEtaFactor R 1) * E - 1 =
      -(map LaurentPolynomial.C (invEtaFactor R 1) *
        (map LaurentPolynomial.C (pentagonalSeries R) - E)) by rw [mul_sub, hmul]; ring]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hE _)
  rw [jSeries_def, show map LaurentPolynomial.C (invEtaFactor R 1) * thetaZ R - P1 * P2 =
    map LaurentPolynomial.C (invEtaFactor R 1) * (thetaZ R - E * P1 * P2) +
      (map LaurentPolynomial.C (invEtaFactor R 1) * E - 1) * (P1 * P2) by ring]
  exact dvd_add (dvd_mul_of_dvd_right htheta _) (dvd_mul_of_dvd_left hinv _)

/-- Truncated finite product formula for `jSeries R` (topology-free): for $N \ge 2n + 2$,
$[q^n] J(z, q) = [q^n] \prod_{i=0}^{N-1} (1 + z q^{i+1})(1 + z^{-1} q^i)$. -/
theorem jSeries_eq_prod_trunc {R : Type*} [CommRing R] {n N : ℕ} (hN : 2 * n + 2 ≤ N) :
    coeff n (jSeries R) =
      coeff n ((∏ i ∈ Finset.range N, (1 + C (LaurentPolynomial.T 1) * X ^ (i + 1))) *
        (∏ i ∈ Finset.range N, (1 + C (LaurentPolynomial.T (-1 : ℤ)) * X ^ i))) := by
  have h := X_pow_dvd_iff.mp (X_pow_dvd_jSeries_sub_trunc (R := R) hN) n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h

/-- Truncated finite product formula for `jSeries R ^ k` (topology-free). -/
theorem jSeries_pow_eq_prod_trunc {R : Type*} [CommRing R] (k : ℕ) {n N : ℕ}
    (hN : 2 * n + 2 ≤ N) :
    coeff n (jSeries R ^ k) =
      coeff n (((∏ i ∈ Finset.range N, (1 + C (LaurentPolynomial.T 1) * X ^ (i + 1))) *
        (∏ i ∈ Finset.range N, (1 + C (LaurentPolynomial.T (-1 : ℤ)) * X ^ i))) ^ k) := by
  have hd := X_pow_dvd_pow_sub_pow (X_pow_dvd_jSeries_sub_trunc (R := R) hN) k
  have h := X_pow_dvd_iff.mp hd n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h

private lemma dvd_one_add_X_pow_trunc_j {R : Type*} [CommRing R] (c : LaurentPolynomial R)
    (n i : ℕ) (hi : n + 1 ≤ i) :
    (X : (LaurentPolynomial R)⟦X⟧) ^ (n + 1) ∣ (1 + C c * X ^ i) - 1 := by
  rw [add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (pow_dvd_pow (X : (LaurentPolynomial R)⟦X⟧) hi) _

/-- Infinite product expansion
$J(z, q) = \prod_{i=0}^\infty (1 + z q^{i+1}) \prod_{i=0}^\infty (1 + z^{-1} q^i)$. -/
theorem jSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace (LaurentPolynomial R)]
    [T2Space (LaurentPolynomial R)] :
    jSeries R =
      (∏' i : ℕ, (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1))) *
        (∏' i : ℕ, (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i)) := by
  have hP1 := hasProd_one_add_mul_pow
    (C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X)
    (constantCoeff_X (R := LaurentPolynomial R))
  have hP2 := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
    (fun d i hi ↦ dvd_one_add_X_pow_trunc_j (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) d i
      (Nat.le_of_not_lt (Finset.mem_range.not.mp hi)))
  ext n
  set N : ℕ := 2 * n + 2
  have hd1 : (X : (LaurentPolynomial R)⟦X⟧) ^ (n + 1) ∣
      (∏' i : ℕ, (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1))) -
        ∏ i ∈ Finset.range N,
          (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1)) := by
    have htprod_rw :
        (∏' i : ℕ, (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1))) =
          ∏' i : ℕ, (1 + (C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X) * X ^ i) :=
      congrArg tprod (funext fun i ↦ by rw [mul_assoc, ← pow_succ'])
    rw [htprod_rw, X_pow_dvd_iff]; intro k hk
    rw [map_sub, hP1.tprod_eq, coeff_mk, sub_eq_zero]
    have hprod_rw2 : (∏ i ∈ Finset.range (k + 1),
        (1 + (C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X) * X ^ i)) =
        ∏ i ∈ Finset.range (k + 1),
          (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1)) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [mul_assoc, ← pow_succ']
    rw [hprod_rw2]
    refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (by omega : k + 1 ≤ N)) fun i hi ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
    exact dvd_one_add_X_pow_trunc_j _ k (i + 1) (by omega)
  have hd2 : (X : (LaurentPolynomial R)⟦X⟧) ^ (n + 1) ∣
      (∏' i : ℕ, (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i)) -
        ∏ i ∈ Finset.range N,
          (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i) := by
    rw [X_pow_dvd_iff]; intro k hk
    rw [map_sub, hP2.tprod_eq, coeff_mk, sub_eq_zero]
    refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (by omega : k + 1 ≤ N)) fun i hi ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
    exact dvd_one_add_X_pow_trunc_j _ k i (by omega)
  set P1 := ∏' i : ℕ, (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1))
  set P2 := ∏' i : ℕ, (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i)
  set Q1 := ∏ i ∈ Finset.range N,
    (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1))
  set Q2 := ∏ i ∈ Finset.range N,
    (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i)
  have hd_prod : (X : (LaurentPolynomial R)⟦X⟧) ^ (n + 1) ∣ P1 * P2 - Q1 * Q2 := by
    rw [show P1 * P2 - Q1 * Q2 = (P1 - Q1) * P2 + Q1 * (P2 - Q2) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right hd2 _)
  have hcoeff := X_pow_dvd_iff.mp hd_prod n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at hcoeff
  rw [jSeries_eq_prod_trunc (n := n) (N := N) le_rfl, ← hcoeff]

private lemma laurent_coeff_finset_sum_fp {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → LaurentPolynomial R) (m : ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      add_apply, ih]

/-- **Andrews' Constant-Term Identity**: for every commutative ring $R$ and
$k \in \mathbb{N}$, $\mathrm{C}\Phi_k(q) = \mathrm{CT}_z\bigl(J(z, q)^k\bigr)$. -/
theorem CPhi_eq_constantTermZ_jSeries_pow {R : Type*} [CommRing R] (k : ℕ) :
    CPhi R k = constantTermZ (jSeries R ^ k) := by
  ext n
  rw [coeff_CPhi, coeff_coeffZ]
  set N : ℕ := 2 * n + 2
  rw [jSeries_pow_eq_prod_trunc k (n := n) (N := N) le_rfl, mul_pow]
  set U : Finset (ℕ × Fin k) := Finset.range N ×ˢ (Finset.univ : Finset (Fin k))
  have hP1 : (∏ i ∈ Finset.range N,
      (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1))) ^ k =
      ∑ top ∈ U.powerset, C (LaurentPolynomial.T (top.card : ℤ) : LaurentPolynomial R) *
        X ^ (top.card + ∑ p ∈ top, p.1) := by
    have hprod_eq : (∏ i ∈ Finset.range N,
        (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1))) ^ k =
        ∏ p ∈ U, (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (p.1 + 1)) := by
      rw [← Finset.prod_pow]
      have hc : ∀ i : ℕ, (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1)) ^ k =
          ∏ _c : Fin k, (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1)) :=
        fun i ↦ by simp
      simp_rw [hc]
      exact (Finset.prod_product' (Finset.range N) (Finset.univ : Finset (Fin k))
        fun i _ ↦ 1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1)).symm
    rw [hprod_eq, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun top _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_pow, LaurentPolynomial.T_pow, mul_one,
      Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      add_comm]
  have hP2 : (∏ i ∈ Finset.range N,
      (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i)) ^ k =
      ∑ bot ∈ U.powerset, C (LaurentPolynomial.T (-(bot.card : ℤ)) : LaurentPolynomial R) *
        X ^ (∑ p ∈ bot, p.1) := by
    have hprod_eq : (∏ i ∈ Finset.range N,
        (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i)) ^ k =
        ∏ p ∈ U, (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ p.1) := by
      rw [← Finset.prod_pow]
      have hc : ∀ i : ℕ,
          (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i) ^ k =
          ∏ _c : Fin k,
            (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i) :=
        fun i ↦ by simp
      simp_rw [hc]
      exact (Finset.prod_product' (Finset.range N) (Finset.univ : Finset (Fin k))
        fun i _ ↦ 1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i).symm
    rw [hprod_eq, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun bot _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_pow, LaurentPolynomial.T_pow,
      Finset.prod_pow_eq_pow_sum, mul_neg, mul_one]
  rw [hP1, hP2, Finset.sum_mul_sum, map_sum, laurent_coeff_finset_sum_fp]
  rw [cphi_eq_sum_powerset k n N (by omega), Nat.cast_sum]
  refine Finset.sum_congr rfl fun top _ ↦ ?_
  rw [map_sum, laurent_coeff_finset_sum_fp, Nat.cast_sum]
  refine Finset.sum_congr rfl fun bot _ ↦ ?_
  rw [show (C (LaurentPolynomial.T (top.card : ℤ) : LaurentPolynomial R) *
      X ^ (top.card + ∑ p ∈ top, p.1)) *
      (C (LaurentPolynomial.T (-(bot.card : ℤ)) : LaurentPolynomial R) *
        X ^ (∑ p ∈ bot, p.1)) =
      C (LaurentPolynomial.T ((top.card : ℤ) + -(bot.card : ℤ)) : LaurentPolynomial R) *
        X ^ (top.card + ∑ p ∈ top, p.1 + ∑ p ∈ bot, p.1) by
    rw [mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add, ← pow_add]]
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs with h1 h2 h3
  · rw [mul_one, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h4
    · simp
    · omega
  · exact False.elim (h2 h1.2.symm)
  · rw [mul_one, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h4
    · exact False.elim (h1 ⟨by omega, h3.symm⟩)
    · simp
  · simp

/-- Row generating series $\mathcal{R}_k(z, q) := \prod_{j=0}^\infty (1 + z q^j)^k$. -/
@[expose] noncomputable def rowGenFun (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] (k : ℕ) : (LaurentPolynomial R)⟦X⟧ :=
  ∏' j : ℕ, (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ j) ^ k

lemma rowGenFun_def (R : Type*) [CommRing R] [TopologicalSpace (LaurentPolynomial R)] (k : ℕ) :
    rowGenFun R k = ∏' j : ℕ, (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ j) ^ k :=
  rfl

private lemma tprod_pow_eq_tprod {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A]
    (f : ℕ → A⟦X⟧) (hf : ∀ d i : ℕ, d + 1 ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ f i - 1) (k : ℕ) :
    (∏' i : ℕ, f i) ^ k = ∏' i : ℕ, f i ^ k := by
  have hp1 := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
    fun d i hi ↦ hf d i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  have hfk : ∀ d i : ℕ, d + 1 ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ f i ^ k - 1 := fun d i hi ↦ by
    have hpow := X_pow_dvd_pow_sub_pow (hf d i hi) k
    rwa [one_pow] at hpow
  have hpk := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
    fun d i hi ↦ hfk d i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  ext n
  have hd1 : (X : A⟦X⟧) ^ (n + 1) ∣ (∏' i : ℕ, f i) - ∏ i ∈ Finset.range (n + 1), f i := by
    rw [X_pow_dvd_iff]; intro m hm
    rw [map_sub, hp1.tprod_eq, coeff_mk, sub_eq_zero]
    exact (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (by omega : m + 1 ≤ n + 1)) fun i hi ↦ by
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
        exact hf m i (by omega)).symm
  have hd1k := X_pow_dvd_pow_sub_pow hd1 k
  rw [← Finset.prod_pow] at hd1k
  have hd2k :
      (X : A⟦X⟧) ^ (n + 1) ∣ (∏' i : ℕ, f i ^ k) - ∏ i ∈ Finset.range (n + 1), f i ^ k := by
    rw [X_pow_dvd_iff]; intro m hm
    rw [map_sub, hpk.tprod_eq, coeff_mk, sub_eq_zero]
    exact (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (by omega : m + 1 ≤ n + 1)) fun i hi ↦ by
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
        exact hfk m i (by omega)).symm
  have hdiff := X_pow_dvd_iff.mp (dvd_sub hd1k hd2k) n (Nat.lt_succ_self n)
  rw [show ((∏' i : ℕ, f i) ^ k - ∏ i ∈ Finset.range (n + 1), f i ^ k) -
      ((∏' i : ℕ, f i ^ k) - ∏ i ∈ Finset.range (n + 1), f i ^ k) =
      (∏' i : ℕ, f i) ^ k - ∏' i : ℕ, f i ^ k by ring, map_sub, sub_eq_zero] at hdiff
  exact hdiff

/-- Andrews' specialized constant-term identity in terms of $\mathcal{R}_k$:
$\mathrm{C}\Phi_k(q) = \mathrm{CT}_z\bigl(\mathcal{R}_k(z q, q) \mathcal{R}_k(z^{-1}, q)\bigr)$. -/
theorem CPhi_eq_constantTermZ_rowGenFun (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] (k : ℕ) :
    CPhi R k =
      constantTermZ
        ((∏' j : ℕ, (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (j + 1)) ^ k) *
          (∏' j : ℕ,
            (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ j) ^ k)) := by
  rw [CPhi_eq_constantTermZ_jSeries_pow, jSeries_eq_tprod R, mul_pow]
  have h1 :
      (∏' i : ℕ, (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1))) ^ k =
        ∏' i : ℕ, (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1)) ^ k :=
    tprod_pow_eq_tprod
      (fun i ↦ 1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1))
      (fun d i hi ↦ dvd_one_add_X_pow_trunc_j _ d (i + 1) (by omega)) k
  have h2 :
      (∏' i : ℕ, (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i)) ^ k =
        ∏' i : ℕ, (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i) ^ k :=
    tprod_pow_eq_tprod
      (fun i ↦ 1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i)
      (fun d i hi ↦ dvd_one_add_X_pow_trunc_j _ d i hi) k
  rw [h1, h2]

/-- Identity $f_1(q)^{-1} = \sum_{n \ge 0} p(n) q^n$. -/
theorem invEtaFactor_one_eq_partitionSeries (R : Type*) [CommRing R] :
    invEtaFactor R 1 = Nat.Partition.partitionSeries R := by
  refine (isUnit_pentagonalSeries R).mul_left_cancel ?_
  rw [← etaFactor_one (R := R), etaFactor_mul_invEtaFactor, etaFactor_one,
    Nat.Partition.pentagonalSeries_mul_partitionSeries]

/-- Generating-series equality $\mathrm{C}\Phi_1(q) = \sum_{n \ge 0} p(n) q^n$. -/
theorem CPhi_one_eq_partitionSeries (R : Type*) [CommRing R] :
    CPhi R 1 = Nat.Partition.partitionSeries R := by
  rw [CPhi_eq_constantTermZ_jSeries_pow, pow_one, jSeries_def]
  change laurentCoeffZ 0 (map LaurentPolynomial.C (invEtaFactor R 1) * thetaZ R) =
    Nat.Partition.partitionSeries R
  rw [coeffZ_map_C_mul]
  change invEtaFactor R 1 * constantTermZ (thetaZ R) = Nat.Partition.partitionSeries R
  rw [constantTermZ_thetaZ, mul_one, invEtaFactor_one_eq_partitionSeries]

/-- One-color generalized Frobenius partitions are equinumerous with ordinary integer partitions:
$c\phi_1(n) = p(n)$. -/
theorem cphi_one_eq_card_partition (n : ℕ) : cphi 1 n = Fintype.card n.Partition := by
  have h := congrArg (coeff n) (CPhi_one_eq_partitionSeries ℤ)
  rw [coeff_CPhi, Nat.Partition.coeff_partitionSeries] at h
  exact Int.ofNat.inj h

end PowerSeries

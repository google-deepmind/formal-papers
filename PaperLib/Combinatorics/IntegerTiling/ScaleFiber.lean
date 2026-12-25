module

public import PaperLib.Combinatorics.IntegerTiling.Folding

import PaperLib.Combinatorics.IntegerTiling.ArrayCoord

/-!
# Periodic Integer Tilings: Scale-$N$ Fibers, Fiber Distance, and Fiber Chains

Scale-$N$ fibers and $N$-fibered sets in a prime direction $p \mid N$, localization to
$D(N)$-grids, maximal $\gcd$-proximity `ZMod.topFiberDist`, and $p$-fiber chains of length
$p^k$ decomposing into $p^{k - 1}$ disjoint $N$-fibers.

## Main declarations

* `ZMod.IsNFiberWithMult`, `ZMod.IsNFiber`, `ZMod.IsNFiberedWithMult`, `ZMod.IsNFibered`.
* `ZMod.topFiberDist`, `ZMod.gcd_val_sub_dvd_topFiberDist`, `ZMod.topFiberDist_eq_self_iff`,
  `ZMod.gcd_val_sub_eq_of_factorization_topFiberDist_lt`,
  `ZMod.gcd_val_sub_eq_of_topFiberDist_eq`.
* `ZMod.IsFiberChain`, `ZMod.IsChainFibered`.
* `ZMod.isNFiberWithMult_and_not_isNFibered_zmod_twelve`,
  `ZMod.topFiberDist_witnesses_zmod_thirty_six`, `ZMod.isFiberChain_and_not_zmod_thirty_six`.

## References

* Izabella Laba, Itay Londner, *The Coven–Meyerowitz tiling conditions for 3 odd prime factors*,
  arXiv:2106.14044 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped Pointwise

namespace ZMod

section NFibers

variable {M : ℕ} [NeZero M]

private lemma sum_setWeight_filter {N : ℕ} (A : Finset (ZMod M)) (y : ZMod N) :
    ∑ x : ZMod M with (x.val : ZMod N) = y, setWeight A x =
      ((A.filter fun x : ZMod M ↦ (x.val : ZMod N) = y).card : ℤ) := by
  simp_rw [setWeight_apply, Finset.sum_ite_mem, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one]; congr 1; ext x; simp [Finset.mem_inter, and_comm]

private lemma sum_setWeight_univ (A : Finset (ZMod M)) :
    ∑ x : ZMod M, setWeight A x = (A.card : ℤ) := by
  simp_rw [setWeight_apply, Finset.sum_ite_mem, Finset.univ_inter, Finset.card_eq_sum_ones,
    Nat.cast_sum, Nat.cast_one]

private lemma single_le_inducedWeight_of_mem {N : ℕ} (A : Finset (ZMod M)) {x : ZMod M}
    (hx : x ∈ A) : (1 : ℤ) ≤ inducedWeight N (setWeight A) (x.val : ZMod N) := by
  rw [inducedWeight_apply, sum_setWeight_filter]
  exact Int.ofNat_le.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)

private lemma topGridStep_dvd_div_prime {N p : ℕ} (hp : p.Prime) (hpN : p ∣ N) (hN : N ≠ 0) :
    topGridStep N ∣ N / p := by
  have hP_dvd : (∏ r ∈ N.primeFactors, r) ∣ N := prod_dvd_of_pairwise_coprime
    (fun q hq r hr hqr ↦ (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
      (Nat.prime_of_mem_primeFactors hr)).mpr hqr)
    fun q hq ↦ Nat.dvd_of_mem_primeFactors hq
  have hP_eq := Finset.mul_prod_erase N.primeFactors id (Nat.mem_primeFactors.mpr ⟨hp, hpN, hN⟩)
  dsimp only [id_eq] at hP_eq
  refine ⟨∏ r ∈ N.primeFactors.erase p, r, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
  rw [Nat.mul_div_cancel' hpN, topGridStep_def]
  calc N = (N / ∏ r ∈ N.primeFactors, r) * ∏ r ∈ N.primeFactors, r :=
        (Nat.div_mul_cancel hP_dvd).symm
    _ = p * ((N / ∏ r ∈ N.primeFactors, r) * ∏ r ∈ N.primeFactors.erase p, r) := by
        rw [← hP_eq]; ring

omit [NeZero M] in
private lemma setMaskPoly_biUnion (Fs : Finset (Finset (ZMod M)))
    (hdisj : (Fs : Set (Finset (ZMod M))).PairwiseDisjoint id) :
    setMaskPoly (Fs.biUnion id) = ∑ F ∈ Fs, setMaskPoly F := by
  classical
  induction Fs using Finset.induction with
  | empty => simp [setMaskPoly_empty]
  | insert F Fs hF ih =>
    have hdisj_F : Disjoint F (Fs.biUnion id) := Finset.disjoint_left.mpr fun x hx hbi ↦
      let ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hbi
      Finset.disjoint_left.mp (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self F Fs))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hG)) fun h ↦ hF (h ▸ hG)) hx hxG
    rw [Finset.biUnion_insert, id_eq, setMaskPoly_disjoint_union hdisj_F, Finset.sum_insert hF,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert F Fs)))]

private lemma cyclotomic_dvd_setMaskPoly_vadd {N d : ℕ} [NeZero N] (hd : d ∣ N) (t : ZMod N)
    {T : Finset (ZMod N)} (hT : Polynomial.cyclotomic d ℤ ∣ setMaskPoly T) :
    Polynomial.cyclotomic d ℤ ∣ setMaskPoly (t +ᵥ T) := by
  have hdvd_XN : Polynomial.cyclotomic d ℤ ∣ (X ^ N - 1 : Polynomial ℤ) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos N) ℤ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hd, NeZero.ne N⟩)
  simpa using dvd_sub (dvd_mul_of_dvd_right hT (X ^ t.val))
    (hdvd_XN.trans (X_pow_sub_one_dvd_X_pow_mul_setMaskPoly_sub_vadd t T))

private lemma card_inter_grid_eq_inducedWeight {N : ℕ} (hNM : N ∣ M) (A : Finset (ZMod M))
    (y : ZMod M) :
    ((A ∩ grid y N).card : ℤ) = inducedWeight N (setWeight A) (y.val : ZMod N) := by
  rw [inducedWeight_eq_sum_castHom hNM, natCast_val_eq_castHom hNM, grid_eq_filter_castHom y hNM]
  simp_rw [setWeight_apply, Finset.sum_ite_mem, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one]; congr 1; exact Finset.inter_comm _ _

/-- Subset $F \subseteq \mathbb{Z}/M\mathbb{Z}$ is an *$N$-fiber of multiplicity $c$* rooted
at $a$ in direction $p$ if $0 < c$ and `inducedWeight N (setWeight F)` equals
`c • setWeight ((a.val : ZMod N) +ᵥ stdFiber p)`. -/
def IsNFiberWithMult (N p c : ℕ) (a : ZMod M) (F : Finset (ZMod M)) : Prop :=
  0 < c ∧ inducedWeight N (setWeight F) =
    (c : ℤ) • setWeight ((a.val : ZMod N) +ᵥ stdFiber (M := N) p)

theorem isNFiberWithMult_def (N p c : ℕ) (a : ZMod M) (F : Finset (ZMod M)) :
    IsNFiberWithMult N p c a F = (0 < c ∧ inducedWeight N (setWeight F) =
      (c : ℤ) • setWeight ((a.val : ZMod N) +ᵥ stdFiber (M := N) p)) := rfl

theorem isNFiberWithMult_iff {N p c : ℕ} {a : ZMod M} {F : Finset (ZMod M)} :
    IsNFiberWithMult N p c a F ↔ 0 < c ∧ inducedWeight N (setWeight F) =
      (c : ℤ) • setWeight ((a.val : ZMod N) +ᵥ stdFiber (M := N) p) := Iff.rfl

theorem IsNFiberWithMult.pos {N p c : ℕ} {a : ZMod M} {F : Finset (ZMod M)}
    (hF : IsNFiberWithMult N p c a F) : 0 < c := hF.1

/-- An $N$-fiber of multiplicity $c$ in prime direction $p \mid N$ ($N \mid M$) has size $c p$. -/
theorem IsNFiberWithMult.card_eq {N p c : ℕ} (hNM : N ∣ M) (hp : p.Prime) (hpN : p ∣ N)
    {a : ZMod M} {F : Finset (ZMod M)} (hF : IsNFiberWithMult N p c a F) : F.card = c * p := by
  have : NeZero N := ⟨(Nat.pos_of_dvd_of_pos hNM (NeZero.pos M)).ne'⟩
  have hsum := sum_inducedWeight N (setWeight F); rw [hF.2, sum_setWeight_univ] at hsum
  exact Nat.cast_injective (R := ℤ) (by
    rw [Nat.cast_mul, ← hsum]; simp [Pi.smul_apply, card_stdFiber hp hpN, mul_comm])

theorem IsNFiberWithMult.nonempty {N p c : ℕ} (hNM : N ∣ M) (hp : p.Prime) (hpN : p ∣ N)
    {a : ZMod M} {F : Finset (ZMod M)} (hF : IsNFiberWithMult N p c a F) : F.Nonempty := by
  rw [← Finset.card_pos, hF.card_eq hNM hp hpN]; exact Nat.mul_pos hF.pos hp.pos

/-- Every $N$-fiber rooted at $a$ in direction $p > 0$ can also be rooted at some $a' \in F$. -/
theorem IsNFiberWithMult.exists_mem_isNFiberWithMult {N p c : ℕ} (hp : 0 < p) {a : ZMod M}
    {F : Finset (ZMod M)} (hF : IsNFiberWithMult N p c a F) :
    ∃ a' ∈ F, IsNFiberWithMult N p c a' F := by
  have hmem : (a.val : ZMod N) ∈ (a.val : ZMod N) +ᵥ stdFiber (M := N) p :=
    Finset.mem_vadd_finset.mpr ⟨0, mem_stdFiber_iff.mpr ⟨0, hp, by simp⟩, by simp⟩
  have hval := congrFun hF.2 (a.val : ZMod N)
  rw [inducedWeight_apply, sum_setWeight_filter, Pi.smul_apply, smul_eq_mul, setWeight_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hmem h, mul_one] at hval
  have hc : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.mpr hF.pos
  obtain ⟨a', ha'⟩ := Finset.card_pos.mp
    (by omega : 0 < (F.filter fun x : ZMod M ↦ (x.val : ZMod N) = (a.val : ZMod N)).card)
  exact ⟨a', (Finset.mem_filter.mp ha').1, hF.pos, by rw [hF.2, (Finset.mem_filter.mp ha').2]⟩

/-- Every $N$-fiber rooted at $a$ in prime direction $p \mid N$ ($N \mid M$) lies in
`grid a (topGridStep N)`. -/
theorem IsNFiberWithMult.subset_grid_topGridStep {N p c : ℕ} (hNM : N ∣ M) (hp : p.Prime)
    (hpN : p ∣ N) {a : ZMod M} {F : Finset (ZMod M)} (hF : IsNFiberWithMult N p c a F) :
    F ⊆ grid a (topGridStep N) := by
  have : NeZero N := ⟨(Nat.pos_of_dvd_of_pos hNM (NeZero.pos M)).ne'⟩
  set D := topGridStep N; have hDN := topGridStep_dvd N; have hDM := hDN.trans hNM
  obtain ⟨t, ht⟩ := topGridStep_dvd_div_prime hp hpN (NeZero.ne N)
  intro x hx; have h1 := single_le_inducedWeight_of_mem F hx (N := N)
  have hmem : (x.val : ZMod N) ∈ (a.val : ZMod N) +ᵥ stdFiber (M := N) p := by
    by_contra hnot; have h0 := congrFun hF.2 (x.val : ZMod N)
    rw [Pi.smul_apply, smul_eq_mul, setWeight_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      mul_zero] at h0; omega
  rcases Finset.mem_vadd_finset.mp hmem with ⟨z, hz, hzx⟩
  rcases mem_stdFiber_iff.mp hz with ⟨k, _, rfl⟩
  rw [grid_eq_filter_castHom a hDM, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
  have hcast (y : ZMod M) : ZMod.castHom hDM (ZMod D) y =
      ZMod.castHom hDN (ZMod D) (y.val : ZMod N) := by
    conv_lhs => rw [← natCast_zmod_val y, map_natCast]
    rw [map_natCast]
  rw [hcast x, hcast a, ← hzx, vadd_eq_add, map_add, map_natCast, ht,
    show k * (D * t) = D * (k * t) by ring, Nat.cast_mul, map_mul, map_natCast, natCast_self,
    zero_mul, add_zero]

/-- Congruence $F(X) \equiv c X^{a \bmod N} \Phi_p(X^{N/p}) \pmod{X^N - 1}$ for an $N$-fiber. -/
theorem IsNFiberWithMult.X_pow_sub_one_dvd_setMaskPoly_sub_scaleFiberPoly {N p c : ℕ}
    (hNM : N ∣ M) (hp : p.Prime) (hpN : p ∣ N) {a : ZMod M} {F : Finset (ZMod M)}
    (hF : IsNFiberWithMult N p c a F) :
    (X ^ N - 1 : Polynomial ℤ) ∣
      setMaskPoly F - (c : ℤ) • (X ^ (a.val % N) * scaleFiberPoly N p 1) := by
  have : NeZero N := ⟨(Nat.pos_of_dvd_of_pos hNM (NeZero.pos M)).ne'⟩
  have h1 := X_pow_sub_one_dvd_maskPoly_sub_inducedWeight hNM (setWeight F)
  have hst : setMaskPoly (stdFiber (M := N) p) = scaleFiberPoly N p 1 := by
    rw [← scaleFiberSet_one p, setMaskPoly_scaleFiberSet hp le_rfl (by simpa using hpN)]
  have h2 : (X ^ N - 1 : Polynomial ℤ) ∣
      (c : ℤ) • setMaskPoly ((a.val : ZMod N) +ᵥ stdFiber (M := N) p) -
        (c : ℤ) • (X ^ (a.val % N) * scaleFiberPoly N p 1) := by
    rw [← smul_sub, zsmul_eq_mul, ← hst, ← ZMod.val_natCast N a.val]
    exact dvd_mul_of_dvd_right (dvd_sub_comm.mp
      (X_pow_sub_one_dvd_X_pow_mul_setMaskPoly_sub_vadd (a.val : ZMod N) (stdFiber (M := N) p))) _
  rw [← setMaskPoly_eq_maskPoly, hF.2, maskPoly_smul, ← setMaskPoly_eq_maskPoly] at h1
  simpa only [sub_add_sub_cancel] using dvd_add h1 h2

/-- For an $N$-fiber $F$ in prime direction $p \mid N$ ($N \mid M$), $\Phi_N(X) \mid F(X)$. -/
theorem IsNFiberWithMult.cyclotomic_dvd_setMaskPoly {N p c : ℕ} (hNM : N ∣ M) (hp : p.Prime)
    (hpN : p ∣ N) {a : ZMod M} {F : Finset (ZMod M)} (hF : IsNFiberWithMult N p c a F) :
    Polynomial.cyclotomic N ℤ ∣ setMaskPoly F := by
  have : NeZero N := ⟨(Nat.pos_of_dvd_of_pos hNM (NeZero.pos M)).ne'⟩
  rw [setMaskPoly_eq_maskPoly, cyclotomic_dvd_maskPoly_iff_mem_span_stdFiber hNM (setWeight F),
    hF.2]
  exact Submodule.smul_mem _ (c : ℤ) (Submodule.subset_span
    ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpN, NeZero.ne N⟩, (a.val : ZMod N), rfl⟩)

/-- Subset $F \subseteq \mathbb{Z}/M\mathbb{Z}$ is an *$N$-fiber of multiplicity $c$* in
direction $p$ if it is rooted at some $a \in \mathbb{Z}/M\mathbb{Z}$. -/
def IsNFiber (N p c : ℕ) (F : Finset (ZMod M)) : Prop := ∃ a : ZMod M, IsNFiberWithMult N p c a F

theorem isNFiber_def (N p c : ℕ) (F : Finset (ZMod M)) :
    IsNFiber N p c F = ∃ a : ZMod M, IsNFiberWithMult N p c a F := rfl

theorem isNFiber_iff {N p c : ℕ} {F : Finset (ZMod M)} :
    IsNFiber N p c F ↔ ∃ a : ZMod M, IsNFiberWithMult N p c a F := Iff.rfl

theorem IsNFiber.card_eq {N p c : ℕ} (hNM : N ∣ M) (hp : p.Prime) (hpN : p ∣ N)
    {F : Finset (ZMod M)} (hF : IsNFiber N p c F) : F.card = c * p :=
  let ⟨_, ha⟩ := hF; ha.card_eq hNM hp hpN

theorem IsNFiber.nonempty {N p c : ℕ} (hNM : N ∣ M) (hp : p.Prime) (hpN : p ∣ N)
    {F : Finset (ZMod M)} (hF : IsNFiber N p c F) : F.Nonempty :=
  let ⟨_, ha⟩ := hF; ha.nonempty hNM hp hpN

theorem IsNFiber.exists_mem_isNFiberWithMult {N p c : ℕ} (hp : 0 < p) {F : Finset (ZMod M)}
    (hF : IsNFiber N p c F) : ∃ a ∈ F, IsNFiberWithMult N p c a F :=
  let ⟨_, ha⟩ := hF; ha.exists_mem_isNFiberWithMult hp

theorem IsNFiber.cyclotomic_dvd_setMaskPoly {N p c : ℕ} (hNM : N ∣ M) (hp : p.Prime) (hpN : p ∣ N)
    {F : Finset (ZMod M)} (hF : IsNFiber N p c F) : Polynomial.cyclotomic N ℤ ∣ setMaskPoly F :=
  let ⟨_, ha⟩ := hF; ha.cyclotomic_dvd_setMaskPoly hNM hp hpN

/-- Subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$ is *$N$-fibered of multiplicity $c$* in
direction $p$ if it is a pairwise disjoint union of $N$-fibers of multiplicity $c$. -/
def IsNFiberedWithMult (N p c : ℕ) (A : Finset (ZMod M)) : Prop :=
  ∃ Fs : Finset (Finset (ZMod M)), (Fs : Set (Finset (ZMod M))).PairwiseDisjoint id ∧
    (∀ F ∈ Fs, IsNFiber N p c F) ∧ A = Fs.biUnion id

theorem isNFiberedWithMult_def (N p c : ℕ) (A : Finset (ZMod M)) :
    IsNFiberedWithMult N p c A = ∃ Fs : Finset (Finset (ZMod M)),
      (Fs : Set (Finset (ZMod M))).PairwiseDisjoint id ∧
        (∀ F ∈ Fs, IsNFiber N p c F) ∧ A = Fs.biUnion id := rfl

theorem isNFiberedWithMult_iff {N p c : ℕ} {A : Finset (ZMod M)} :
    IsNFiberedWithMult N p c A ↔ ∃ Fs : Finset (Finset (ZMod M)),
      (Fs : Set (Finset (ZMod M))).PairwiseDisjoint id ∧
        (∀ F ∈ Fs, IsNFiber N p c F) ∧ A = Fs.biUnion id := Iff.rfl

@[simp]
theorem isNFiberedWithMult_empty (N p c : ℕ) : IsNFiberedWithMult N p c (∅ : Finset (ZMod M)) :=
  ⟨∅, by simp, fun _ h ↦ absurd h (Finset.notMem_empty _), rfl⟩

/-- Subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$ is *$N$-fibered* in direction $p$ if it is
$N$-fibered of some multiplicity $c$. -/
def IsNFibered (N p : ℕ) (A : Finset (ZMod M)) : Prop := ∃ c : ℕ, IsNFiberedWithMult N p c A

theorem isNFibered_def (N p : ℕ) (A : Finset (ZMod M)) :
    IsNFibered N p A = ∃ c : ℕ, IsNFiberedWithMult N p c A := rfl

theorem isNFibered_iff {N p : ℕ} {A : Finset (ZMod M)} :
    IsNFibered N p A ↔ ∃ c : ℕ, IsNFiberedWithMult N p c A := Iff.rfl

@[simp]
theorem isNFibered_empty (N p : ℕ) : IsNFibered N p (∅ : Finset (ZMod M)) :=
  ⟨1, isNFiberedWithMult_empty N p 1⟩

theorem IsNFiberedWithMult.card_eq_mul {N p c : ℕ} (hNM : N ∣ M) (hp : p.Prime) (hpN : p ∣ N)
    {A : Finset (ZMod M)} {Fs : Finset (Finset (ZMod M))}
    (hdisj : (Fs : Set (Finset (ZMod M))).PairwiseDisjoint id)
    (hfib : ∀ F ∈ Fs, IsNFiber N p c F) (hA : A = Fs.biUnion id) :
    A.card = Fs.card * (c * p) := by
  rw [hA, Finset.card_biUnion (fun F hF G hG hne ↦ hdisj hF hG hne)]
  simpa using Finset.sum_congr rfl fun F hF ↦ (hfib F hF).card_eq hNM hp hpN

theorem IsNFiberedWithMult.cyclotomic_dvd_setMaskPoly {N p c : ℕ} (hNM : N ∣ M) (hp : p.Prime)
    (hpN : p ∣ N) {A : Finset (ZMod M)} (hA : IsNFiberedWithMult N p c A) :
    Polynomial.cyclotomic N ℤ ∣ setMaskPoly A := by
  rcases hA with ⟨Fs, hdisj, hfib, rfl⟩; rw [setMaskPoly_biUnion Fs hdisj]
  exact Finset.dvd_sum fun F hF ↦ (hfib F hF).cyclotomic_dvd_setMaskPoly hNM hp hpN

theorem IsNFibered.cyclotomic_dvd_setMaskPoly {N p : ℕ} (hNM : N ∣ M) (hp : p.Prime) (hpN : p ∣ N)
    {A : Finset (ZMod M)} (hA : IsNFibered N p A) : Polynomial.cyclotomic N ℤ ∣ setMaskPoly A :=
  let ⟨_, hc⟩ := hA; hc.cyclotomic_dvd_setMaskPoly hNM hp hpN

/-- At $N = M$ and $c = 1$, $M$-fiberedness in prime direction $p \mid M$ coincides with
`ZMod.IsTopFibered`. -/
theorem isNFiberedWithMult_self_one_iff_isTopFibered {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (A : Finset (ZMod M)) : IsNFiberedWithMult M p 1 A ↔ IsTopFibered p A := by
  classical
  have hdiv : M / p ∣ M := Nat.div_dvd_of_dvd hpM
  refine ⟨fun ⟨Fs, _, hfib, hA⟩ ↦ isTopFibered_iff.mpr fun x hx ↦ ?_, fun htop ↦ ?_⟩
  · rcases Finset.mem_biUnion.mp (hA ▸ hx) with ⟨F, hFs, hxF⟩
    rcases hfib F hFs with ⟨a, _, hw⟩
    have hF_eq : F = a +ᵥ stdFiber (M := M) p := by
      ext z; have hz := congrFun hw z
      rw [inducedWeight_self, Nat.cast_one, one_smul, natCast_zmod_val, setWeight_apply,
        setWeight_apply] at hz
      by_cases h1 : z ∈ F <;> by_cases h2 : z ∈ a +ᵥ stdFiber (M := M) p <;> simp [h1, h2] at hz ⊢
    dsimp only [id_eq] at hxF; rw [hF_eq, vadd_stdFiber_eq_grid hp hpM] at hxF
    rw [grid_eq_of_mem hdiv hxF, ← vadd_stdFiber_eq_grid hp hpM, ← hF_eq, hA]
    exact Finset.subset_biUnion_of_mem id hFs
  · rw [isTopFibered_iff] at htop
    refine ⟨A.image (fun x ↦ grid x (M / p)), ?_, ?_, ?_⟩
    · intro F₁ hF₁ F₂ hF₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hF₁) with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hF₂) with ⟨x₂, _, rfl⟩
      rw [Function.onFun, id_eq, Finset.disjoint_left]
      exact fun z hz₁ hz₂ ↦ hne ((grid_eq_of_mem hdiv hz₁).symm.trans (grid_eq_of_mem hdiv hz₂))
    · intro F hF; rcases Finset.mem_image.mp hF with ⟨a, _, rfl⟩
      refine ⟨a, Nat.one_pos, ?_⟩; ext z
      rw [inducedWeight_self, Pi.smul_apply, smul_eq_mul, Nat.cast_one, one_mul, natCast_zmod_val,
        vadd_stdFiber_eq_grid hp hpM]
    · exact Finset.Subset.antisymm (fun x hx ↦ Finset.mem_biUnion.mpr
          ⟨grid x (M / p), Finset.mem_image_of_mem _ hx, self_mem_grid x (M / p)⟩)
        (Finset.biUnion_subset.mpr fun F hF ↦ by
          rcases Finset.mem_image.mp hF with ⟨x, hx, rfl⟩; exact htop x hx)

/-- If `inducedWeight N (setWeight A)` takes values in `{0, c}` ($0 < c$) and its support is
closed under $N$-fibers in direction $p \mid N$ ($N \mid M$), then
`IsNFiberedWithMult N p c A`. -/
theorem isNFiberedWithMult_of_forall_inducedWeight_mem_zero_or {N p c : ℕ} (hNM : N ∣ M)
    (hp : p.Prime) (hpN : p ∣ N) (hc : 0 < c) (A : Finset (ZMod M))
    (hvals : ∀ y : ZMod N,
      inducedWeight N (setWeight A) y = 0 ∨ inducedWeight N (setWeight A) y = (c : ℤ))
    (hclosed : ∀ y : ZMod N, inducedWeight N (setWeight A) y = (c : ℤ) →
      ∀ z ∈ y +ᵥ stdFiber (M := N) p, inducedWeight N (setWeight A) z = (c : ℤ)) :
    IsNFiberedWithMult N p c A := by
  classical
  have : NeZero N := ⟨(Nat.pos_of_dvd_of_pos hNM (NeZero.pos M)).ne'⟩
  have hdiv : N / p ∣ N := Nat.div_dvd_of_dvd hpN
  let S := Finset.univ.filter fun y : ZMod N ↦ inducedWeight N (setWeight A) y = (c : ℤ)
  let F_of (y : ZMod N) : Finset (ZMod M) := A.filter fun x ↦ (x.val : ZMod N) ∈ grid y (N / p)
  refine ⟨S.image F_of, ?_, ?_, ?_⟩
  · intro F₁ hF₁ F₂ hF₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hF₁) with ⟨y₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hF₂) with ⟨y₂, _, rfl⟩
    rw [Function.onFun, id_eq, Finset.disjoint_left]
    intro x hx₁ hx₂; dsimp only [id_eq] at hx₂; rw [Finset.mem_filter] at hx₁ hx₂
    have heq := (grid_eq_of_mem hdiv hx₁.2).symm.trans (grid_eq_of_mem hdiv hx₂.2)
    exact hne (by dsimp only [F_of]; rw [heq])
  · intro F hF; rcases Finset.mem_image.mp hF with ⟨y, hy, rfl⟩
    have hyc : inducedWeight N (setWeight A) y = (c : ℤ) := (Finset.mem_filter.mp hy).2
    have hcz : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.mpr hc
    obtain ⟨a, ha⟩ := Finset.card_pos.mp
      (by rw [inducedWeight_apply, sum_setWeight_filter] at hyc; omega :
        0 < (A.filter fun x : ZMod M ↦ (x.val : ZMod N) = y).card)
    refine ⟨a, hc, ?_⟩; rw [(Finset.mem_filter.mp ha).2, vadd_stdFiber_eq_grid hp hpN]
    ext z; rw [inducedWeight_apply, sum_setWeight_filter, Pi.smul_apply, smul_eq_mul,
      setWeight_apply]
    by_cases hz : z ∈ grid y (N / p)
    · have hfeq : (F_of y).filter (fun x : ZMod M ↦ (x.val : ZMod N) = z) =
          A.filter fun x ↦ (x.val : ZMod N) = z := by
        ext x; simp only [F_of, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hz⟩, h.2⟩⟩
      have hzc := hclosed y hyc z (by rwa [vadd_stdFiber_eq_grid hp hpN])
      rw [inducedWeight_apply, sum_setWeight_filter] at hzc
      rw [hfeq, hzc, ite_eq_left_iff.mpr fun h ↦ absurd hz h, mul_one]
    · have hfeq : (F_of y).filter (fun x : ZMod M ↦ (x.val : ZMod N) = z) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          hz ((Finset.mem_filter.mp hx).2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2)
      rw [hfeq, Finset.card_empty, Nat.cast_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hz, mul_zero]
  · refine Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.biUnion_subset.mpr fun F hF ↦ by
        rcases Finset.mem_image.mp hF with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _)
    have hge := single_le_inducedWeight_of_mem A hx (N := N)
    have hyc := (hvals (x.val : ZMod N)).resolve_left fun h0 ↦ by omega
    exact Finset.mem_biUnion.mpr ⟨F_of (x.val : ZMod N),
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc⟩),
      Finset.mem_filter.mpr ⟨hx, self_mem_grid _ _⟩⟩

/-- **$D(N)$-Grid Localization**: for $N \mid M$ and prime $p \mid N$, `A` is $N$-fibered of
multiplicity $c$ iff `A ∩ grid x (topGridStep N)` is for every `x`. -/
theorem isNFibered_iff_forall_grid_topGridStep {N p c : ℕ} (hNM : N ∣ M) (hp : p.Prime)
    (hpN : p ∣ N) (A : Finset (ZMod M)) :
    IsNFiberedWithMult N p c A ↔
      ∀ x : ZMod M, IsNFiberedWithMult N p c (A ∩ grid x (topGridStep N)) := by
  classical
  have : NeZero N := ⟨(Nat.pos_of_dvd_of_pos hNM (NeZero.pos M)).ne'⟩
  set D := topGridStep N; have hDM := (topGridStep_dvd N).trans hNM
  have hD_pos := Nat.pos_of_dvd_of_pos hDM (NeZero.pos M)
  have hD_le := Nat.le_of_dvd (NeZero.pos M) hDM
  refine ⟨fun ⟨Fs, hdisj, hfib, hA⟩ x ↦ ?_, fun hall ↦ ?_⟩
  · refine ⟨Fs.filter fun F ↦ F ⊆ grid x D,
      hdisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
      fun F hF ↦ hfib F (Finset.mem_filter.mp hF).1, ?_⟩
    ext z; simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq, Finset.mem_filter]
    refine ⟨fun ⟨hzA, hzx⟩ ↦ ?_, fun ⟨F, ⟨hFs, hFx⟩, hzF⟩ ↦
        ⟨hA ▸ Finset.mem_biUnion.mpr ⟨F, hFs, hzF⟩, hFx hzF⟩⟩
    rcases Finset.mem_biUnion.mp (hA ▸ hzA) with ⟨F, hFs, hzF⟩
    rcases hfib F hFs with ⟨a, ha⟩; have hF_sub := ha.subset_grid_topGridStep hNM hp hpN
    exact ⟨F, ⟨hFs, ((grid_eq_of_mem hDM (hF_sub hzF)).symm.trans
      (grid_eq_of_mem hDM hzx)) ▸ hF_sub⟩, hzF⟩
  · choose Fs_r hdisj_r hfib_r hA_r using fun r : ℕ ↦ hall (r : ZMod M)
    have hgrid_r {z : ZMod M} {r : ℕ} (hr : r < D) : z ∈ grid (r : ZMod M) D ↔ z.val % D = r := by
      rw [mem_grid_iff_mod_eq hDM, val_natCast_of_lt (hr.trans_le hD_le), Nat.mod_eq_of_lt hr]
    refine ⟨(Finset.range D).biUnion Fs_r, ?_,
      fun F hF ↦ let ⟨r, _, hFr⟩ := Finset.mem_biUnion.mp hF; hfib_r r F hFr, ?_⟩
    · intro F₁ hF₁ F₂ hF₂ hne
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hF₁) with ⟨r₁, hr₁, hFr₁⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hF₂) with ⟨r₂, hr₂, hFr₂⟩
      rcases eq_or_ne r₁ r₂ with rfl | hr_ne
      · exact hdisj_r r₁ hFr₁ hFr₂ hne
      · rw [Function.onFun, id_eq, Finset.disjoint_left]
        intro z hz₁ hz₂
        have h1 := (Finset.mem_inter.mp (hA_r r₁ ▸ Finset.mem_biUnion.mpr ⟨F₁, hFr₁, hz₁⟩)).2
        have h2 := (Finset.mem_inter.mp (hA_r r₂ ▸ Finset.mem_biUnion.mpr ⟨F₂, hFr₂, hz₂⟩)).2
        exact hr_ne (((hgrid_r (Finset.mem_range.mp hr₁)).mp h1).symm.trans
          ((hgrid_r (Finset.mem_range.mp hr₂)).mp h2))
    · ext z; simp only [Finset.mem_biUnion, id_eq]
      refine ⟨fun hzA ↦ ?_, fun ⟨F, ⟨r, _, hFr⟩, hzF⟩ ↦
          (Finset.mem_inter.mp (hA_r r ▸ Finset.mem_biUnion.mpr ⟨F, hFr, hzF⟩)).1⟩
      set r := z.val % D; have hr := Nat.mod_lt z.val hD_pos
      rcases Finset.mem_biUnion.mp
          (hA_r r ▸ Finset.mem_inter.mpr ⟨hzA, (hgrid_r hr).mpr rfl⟩) with ⟨F, hFr, hzF⟩
      exact ⟨F, ⟨r, Finset.mem_range.mpr hr, hFr⟩, hzF⟩

/-- If `inducedWeight N (setWeight A)` is $\ge c > 0$ on `(a.val : ZMod N) +ᵥ stdFiber p`, then
$A$ contains an $N$-fiber of multiplicity $c$ rooted at $a$. -/
theorem exists_isNFiber_subset_of_inducedWeight {N p c : ℕ} (hc : 0 < c) (a : ZMod M)
    (A : Finset (ZMod M))
    (hw : ∀ z ∈ (a.val : ZMod N) +ᵥ stdFiber (M := N) p,
      (c : ℤ) ≤ inducedWeight N (setWeight A) z) : ∃ F ⊆ A, IsNFiberWithMult N p c a F := by
  classical
  let G := (a.val : ZMod N) +ᵥ stdFiber (M := N) p
  have hex : ∀ z : ZMod N, ∃ Fz : Finset (ZMod M),
      Fz ⊆ A.filter (fun x : ZMod M ↦ (x.val : ZMod N) = z) ∧
        (z ∈ G → Fz.card = c) ∧ (z ∉ G → Fz = ∅) := fun z ↦ by
    by_cases hz : z ∈ G
    · have hzw := hw z hz; rw [inducedWeight_apply, sum_setWeight_filter] at hzw
      obtain ⟨Fz, hsub, hcard⟩ := Finset.exists_subset_card_eq (Int.ofNat_le.mp hzw)
      exact ⟨Fz, hsub, fun _ ↦ hcard, fun h ↦ absurd hz h⟩
    · exact ⟨∅, Finset.empty_subset _, fun h ↦ absurd h hz, fun _ ↦ rfl⟩
  choose Fz hFz_sub hFz_card hFz_empty using hex
  refine ⟨G.biUnion Fz, Finset.biUnion_subset.mpr fun z _ ↦
    (hFz_sub z).trans (Finset.filter_subset _ _), hc, ?_⟩
  ext z; rw [inducedWeight_apply, sum_setWeight_filter, Pi.smul_apply, smul_eq_mul,
    setWeight_apply]
  have hfib_eq : (G.biUnion Fz).filter (fun x : ZMod M ↦ (x.val : ZMod N) = z) = Fz z := by
    ext x; simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨w, _, hxw⟩, hxz⟩ ↦ (hxz ▸ (Finset.mem_filter.mp (hFz_sub w hxw)).2.symm) ▸ hxw,
      fun hxz ↦ if hzG : z ∈ G then ⟨⟨z, hzG, hxz⟩, (Finset.mem_filter.mp (hFz_sub z hxz)).2⟩
        else absurd (hFz_empty z hzG ▸ hxz) (Finset.notMem_empty _)⟩
  rw [hfib_eq]
  by_cases hzG : z ∈ G
  · rw [hFz_card z hzG, ite_eq_left_iff.mpr fun h ↦ absurd hzG h, mul_one]
  · rw [hFz_empty z hzG, Finset.card_empty, Nat.cast_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hzG, mul_zero]

/-- If `(A ∩ grid y N).card ≥ c > 0` for all $y$ projecting into `(a.val : ZMod N) +ᵥ stdFiber p`,
then $A$ contains an $N$-fiber of multiplicity $c$ rooted at $a$. -/
theorem exists_isNFiber_subset_of_card_inter_grid {N p c : ℕ} (hNM : N ∣ M) (hc : 0 < c)
    (a : ZMod M) (A : Finset (ZMod M))
    (hcard : ∀ y : ZMod M, (y.val : ZMod N) ∈ (a.val : ZMod N) +ᵥ stdFiber (M := N) p →
      c ≤ (A ∩ grid y N).card) : ∃ F ⊆ A, IsNFiberWithMult N p c a F := by
  have : NeZero N := ⟨(Nat.pos_of_dvd_of_pos hNM (NeZero.pos M)).ne'⟩
  refine exists_isNFiber_subset_of_inducedWeight hc a A fun z hz ↦ ?_
  let y : ZMod M := (z.val : ZMod M)
  have hyz : (y.val : ZMod N) = z := by
    dsimp [y]
    rw [val_natCast_of_lt ((val_lt z).trans_le (Nat.le_of_dvd (NeZero.pos M) hNM)),
      natCast_zmod_val]
  rw [← hyz, ← card_inter_grid_eq_inducedWeight hNM A y]
  exact Int.ofNat_le.mpr (hcard y (hyz.symm ▸ hz))

end NFibers

section TopFiberDist

/-- Maximal $\gcd$-proximity $\max_{z \in a + F_p} \gcd(\mathrm{val}(z - x), M)$ from $x$ to
$a + F_p$. -/
def topFiberDist {M : ℕ} (p : ℕ) (a x : ZMod M) : ℕ :=
  (a +ᵥ stdFiber (M := M) p).sup fun z ↦ Nat.gcd (z - x).val M

theorem topFiberDist_def {M : ℕ} (p : ℕ) (a x : ZMod M) :
    topFiberDist p a x = (a +ᵥ stdFiber (M := M) p).sup fun z ↦ Nat.gcd (z - x).val M := rfl

@[simp, grind =]
theorem topFiberDist_zero {M : ℕ} (a x : ZMod M) : topFiberDist 0 a x = 0 := by
  simp [topFiberDist_def, stdFiber_def]

@[simp, grind =]
theorem topFiberDist_add_right {M : ℕ} (p : ℕ) (a x t : ZMod M) :
    topFiberDist p (a + t) (x + t) = topFiberDist p a x := by
  rw [topFiberDist_def, topFiberDist_def]
  refine le_antisymm (Finset.sup_le fun z hz ↦ ?_) (Finset.sup_le fun z hz ↦ ?_)
  · rcases Finset.mem_vadd_finset.mp hz with ⟨f, hf, rfl⟩
    simp only [vadd_eq_add, show a + t + f - (x + t) = a + f - x by ring]
    exact Finset.le_sup (f := fun w : ZMod M ↦ Nat.gcd (w - x).val M)
      (Finset.mem_vadd_finset.mpr ⟨f, hf, vadd_eq_add a f⟩)
  · rcases Finset.mem_vadd_finset.mp hz with ⟨f, hf, rfl⟩
    simp only [vadd_eq_add, show a + f - x = a + t + f - (x + t) by ring]
    exact Finset.le_sup (f := fun w : ZMod M ↦ Nat.gcd (w - (x + t)).val M)
      (Finset.mem_vadd_finset.mpr ⟨f, hf, vadd_eq_add (a + t) f⟩)

theorem le_topFiberDist_of_mem {M : ℕ} {p : ℕ} {a x z : ZMod M}
    (hz : z ∈ a +ᵥ stdFiber (M := M) p) : Nat.gcd (z - x).val M ≤ topFiberDist p a x :=
  Finset.le_sup (f := fun w : ZMod M ↦ Nat.gcd (w - x).val M) hz

/-- For $0 < p$, `topFiberDist p a x` is attained by some $z \in a + F_p$. -/
theorem exists_mem_vadd_stdFiber_gcd_eq_topFiberDist {M : ℕ} {p : ℕ} (hp : 0 < p)
    (a x : ZMod M) :
    ∃ z ∈ a +ᵥ stdFiber (M := M) p, Nat.gcd (z - x).val M = topFiberDist p a x := by
  have ha : a ∈ a +ᵥ stdFiber (M := M) p :=
    Finset.mem_vadd_finset.mpr ⟨0, mem_stdFiber_iff.mpr ⟨0, hp, by simp⟩, by simp⟩
  obtain ⟨z, hz, hgz⟩ := Finset.exists_mem_eq_sup _ ⟨a, ha⟩
    (fun w : ZMod M ↦ Nat.gcd (w - x).val M)
  exact ⟨z, hz, hgz.symm⟩

theorem topFiberDist_dvd {M : ℕ} {p : ℕ} (hp : 0 < p) (a x : ZMod M) : topFiberDist p a x ∣ M :=
  let ⟨_, _, hgz⟩ := exists_mem_vadd_stdFiber_gcd_eq_topFiberDist hp a x
  hgz ▸ Nat.gcd_dvd_right _ M

theorem topFiberDist_pos {M : ℕ} [NeZero M] {p : ℕ} (hp : 0 < p) (a x : ZMod M) :
    0 < topFiberDist p a x :=
  Nat.pos_of_dvd_of_pos (topFiberDist_dvd hp a x) (NeZero.pos M)

private lemma div_prime_eq_pow_mul_primeCofactor {M p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (hM : M ≠ 0) : M / p = p ^ (M.factorization p - 1) * primeCofactor M p :=
  Nat.eq_of_mul_eq_mul_left hp.pos <| by
    have hα := Nat.Prime.factorization_pos_of_dvd hp hM hpM
    calc p * (M / p) = M := Nat.mul_div_cancel' hpM
      _ = p ^ M.factorization p * primeCofactor M p :=
            (pow_factorization_mul_primeCofactor M p).symm
      _ = p * (p ^ (M.factorization p - 1) * primeCofactor M p) := by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hα]

private lemma dvd_gcd_val_sub_iff_of_mem_vadd_stdFiber {M : ℕ} [NeZero M] {p : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) {a x z : ZMod M} (hz : z ∈ a +ᵥ stdFiber (M := M) p) {q m : ℕ}
    (hq : q ∈ M.primeFactors) (hm : m ≤ M.factorization q)
    (hm_p : q = p → m ≤ M.factorization p - 1) :
    q ^ m ∣ Nat.gcd (z - x).val M ↔ q ^ m ∣ Nat.gcd (a - x).val M := by
  have hqm_M : q ^ m ∣ M := (pow_dvd_pow q hm).trans (Nat.ordProj_dvd M q)
  have hqm_Mp : q ^ m ∣ M / p := by
    rw [div_prime_eq_pow_mul_primeCofactor hp hpM (NeZero.ne M)]
    rcases eq_or_ne p q with rfl | hpq
    · exact dvd_mul_of_dvd_left (pow_dvd_pow p (hm_p rfl)) _
    · exact dvd_mul_of_dvd_right ((pow_dvd_pow q hm).trans
        (pow_factorization_dvd_primeCofactor_of_ne M hpq.symm
          (Nat.prime_of_mem_primeFactors hq))) _
  rcases Finset.mem_vadd_finset.mp hz with ⟨f, hf, rfl⟩
  rcases mem_stdFiber_iff.mp hf with ⟨k, _, rfl⟩
  rw [vadd_eq_add]
  have hcast : ((a + ((k * (M / p) : ℕ) : ZMod M) - x).val : ZMod (q ^ m)) =
      ((a - x).val : ZMod (q ^ m)) := by
    rw [natCast_val_eq_castHom hqm_M, natCast_val_eq_castHom hqm_M, add_sub_right_comm, map_add,
      map_natCast, Nat.cast_mul]
    obtain ⟨t, ht⟩ := hqm_Mp
    rw [ht, Nat.cast_mul, natCast_self, zero_mul, mul_zero, add_zero]
  rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff, and_iff_left hqm_M, and_iff_left hqm_M,
    ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, hcast]

private lemma topFiberDist_dichotomy {M : ℕ} [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (a x : ZMod M) :
    ((∀ z ∈ a +ᵥ stdFiber (M := M) p, Nat.gcd (z - x).val M = Nat.gcd (a - x).val M) ∧
        (Nat.gcd (a - x).val M).factorization p < M.factorization p - 1) ∨
      ∃ z₀ ∈ a +ᵥ stdFiber (M := M) p,
        (Nat.gcd (z₀ - x).val M).factorization p = M.factorization p ∧
          ∀ z ∈ a +ᵥ stdFiber (M := M) p, Nat.gcd (z - x).val M ∣ Nat.gcd (z₀ - x).val M := by
  set α := M.factorization p
  have hα_pos := Nat.Prime.factorization_pos_of_dvd hp (NeZero.ne M) hpM
  have hpM_mem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpM, NeZero.ne M⟩
  have hg_ne (y : ZMod M) : Nat.gcd (y - x).val M ≠ 0 :=
    (Nat.gcd_pos_of_pos_right _ (NeZero.pos M)).ne'
  have hfac_eq (y₁ y₂ : ZMod M) (q : ℕ)
      (hiff : ∀ k ≤ M.factorization q,
        k ≤ (Nat.gcd (y₁ - x).val M).factorization q ↔
          k ≤ (Nat.gcd (y₂ - x).val M).factorization q) :
      (Nat.gcd (y₁ - x).val M).factorization q = (Nat.gcd (y₂ - x).val M).factorization q :=
    le_antisymm
      ((hiff _ ((Nat.factorization_le_iff_dvd (hg_ne y₁) (NeZero.ne M)).mpr
        (Nat.gcd_dvd_right _ _) q)).mp le_rfl)
      ((hiff _ ((Nat.factorization_le_iff_dvd (hg_ne y₂) (NeZero.ne M)).mpr
        (Nat.gcd_dvd_right _ _) q)).mpr le_rfl)
  have hq_fac_eq z (hz : z ∈ a +ᵥ stdFiber (M := M) p) q (hq : q ∈ M.primeFactors) (hqp : q ≠ p) :
      (Nat.gcd (z - x).val M).factorization q = (Nat.gcd (a - x).val M).factorization q :=
    hfac_eq z a q fun k hk ↦ by
      rw [← (Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization (hg_ne z),
        ← (Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization (hg_ne a)]
      exact dvd_gcd_val_sub_iff_of_mem_vadd_stdFiber hp hpM hz hq hk (fun h ↦ absurd h hqp)
  by_cases hdiv_prev : p ^ (α - 1) ∣ (a - x).val
  · right; have hpα_M := Nat.ordProj_dvd M p; obtain ⟨r, hr⟩ := hdiv_prev
    have : Fact p.Prime := ⟨hp⟩
    let u := ZMod.unitOfCoprime (primeCofactor M p) (coprime_primeCofactor_prime hp)
    let k₀ := ((-(r : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) : ZMod p)).val
    let z₀ : ZMod M := a + ((k₀ * (M / p) : ℕ) : ZMod M)
    have hz₀_mem : z₀ ∈ a +ᵥ stdFiber (M := M) p :=
      Finset.mem_vadd_finset.mpr ⟨_, mem_stdFiber_iff.mpr ⟨k₀, ZMod.val_lt _, rfl⟩, rfl⟩
    have hcast_rk : ((r + k₀ * primeCofactor M p : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, Nat.cast_mul, natCast_zmod_val,
        ← ZMod.coe_unitOfCoprime (primeCofactor M p) (coprime_primeCofactor_prime hp),
        mul_assoc, show ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (u : ZMod p) = 1 from by
          exact_mod_cast Units.inv_mul u, mul_one, add_neg_cancel]
    obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff (r + k₀ * primeCofactor M p) p).mp hcast_rk
    have hpα_z₀ : p ^ α ∣ (z₀ - x).val := (ZMod.natCast_eq_zero_iff _ _).mp <| by
      rw [natCast_val_eq_castHom hpα_M,
        show z₀ - x = (((a - x).val + k₀ * (M / p) : ℕ) : ZMod M) from by
          dsimp [z₀]; rw [Nat.cast_add, natCast_zmod_val, add_sub_right_comm],
        map_natCast, hr, div_prime_eq_pow_mul_primeCofactor hp hpM (NeZero.ne M),
        show p ^ (α - 1) * r + k₀ * (p ^ (α - 1) * primeCofactor M p) =
          p ^ (α - 1) * (r + k₀ * primeCofactor M p) by ring,
        ht, show p ^ (α - 1) * (p * t) = p ^ α * t by
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hα_pos],
        Nat.cast_mul, natCast_self, zero_mul]
    have hfac_z₀ : (Nat.gcd (z₀ - x).val M).factorization p = α := le_antisymm
      ((Nat.factorization_le_iff_dvd (hg_ne z₀) (NeZero.ne M)).mpr (Nat.gcd_dvd_right _ _) p)
      ((hp.pow_dvd_iff_le_factorization (hg_ne z₀)).mp (Nat.dvd_gcd hpα_z₀ hpα_M))
    refine ⟨z₀, hz₀_mem, hfac_z₀, fun z hz ↦ ?_⟩
    rw [gcd_val_sub_eq_prod_pow_factorization z x, gcd_val_sub_eq_prod_pow_factorization z₀ x]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ ?_
    rcases eq_or_ne q p with rfl | hqp
    · exact hfac_z₀ ▸ pow_dvd_pow q ((Nat.factorization_le_iff_dvd (hg_ne z) (NeZero.ne M)).mpr
        (Nat.gcd_dvd_right _ _) q)
    · rw [hq_fac_eq z hz q hq hqp, hq_fac_eq z₀ hz₀_mem q hq hqp]
  · left
    have ha_lt : (Nat.gcd (a - x).val M).factorization p < α - 1 := by
      by_contra hge; exact hdiv_prev (((hp.pow_dvd_iff_le_factorization (hg_ne a)).mpr
        (not_lt.mp hge)).trans (Nat.gcd_dvd_left _ _))
    refine ⟨fun z hz ↦ ?_, ha_lt⟩
    have hz_lt : (Nat.gcd (z - x).val M).factorization p < α - 1 := by
      by_contra hge; exact hdiv_prev (((dvd_gcd_val_sub_iff_of_mem_vadd_stdFiber hp hpM hz hpM_mem
        (Nat.sub_le α 1) fun _ ↦ le_rfl).mp
        ((hp.pow_dvd_iff_le_factorization (hg_ne z)).mpr (not_lt.mp hge))).trans
        (Nat.gcd_dvd_left _ _))
    rw [gcd_val_sub_eq_prod_pow_factorization z x, gcd_val_sub_eq_prod_pow_factorization a x]
    refine Finset.prod_congr rfl fun q hq ↦ congrArg (q ^ ·) ?_
    rcases eq_or_ne q p with rfl | hqp
    · refine hfac_eq z a q fun k _ ↦ ?_
      rcases le_or_gt k (α - 1) with hk_le | hk_gt
      · rw [← hp.pow_dvd_iff_le_factorization (hg_ne z),
          ← hp.pow_dvd_iff_le_factorization (hg_ne a)]
        exact dvd_gcd_val_sub_iff_of_mem_vadd_stdFiber hp hpM hz hpM_mem
          (hk_le.trans (Nat.sub_le α 1)) fun _ ↦ hk_le
      · exact ⟨fun h ↦ (hz_lt.not_gt (hk_gt.trans_le h)).elim,
          fun h ↦ (ha_lt.not_gt (hk_gt.trans_le h)).elim⟩
    · exact hq_fac_eq z hz q hq hqp

private lemma topFiberDist_eq_of_dichotomy_right {M : ℕ} [NeZero M] {p : ℕ} (hp : 0 < p)
    {a x z₀ : ZMod M} (hz₀ : z₀ ∈ a +ᵥ stdFiber (M := M) p)
    (hdvd : ∀ z ∈ a +ᵥ stdFiber (M := M) p, Nat.gcd (z - x).val M ∣ Nat.gcd (z₀ - x).val M) :
    topFiberDist p a x = Nat.gcd (z₀ - x).val M := by
  obtain ⟨z₁, hz₁, hgz₁⟩ := exists_mem_vadd_stdFiber_gcd_eq_topFiberDist hp a x
  have hpos : 0 < Nat.gcd (z₀ - x).val M := Nat.gcd_pos_of_pos_right _ (NeZero.pos M)
  exact le_antisymm (hgz₁ ▸ Nat.le_of_dvd hpos (hdvd z₁ hz₁)) (le_topFiberDist_of_mem hz₀)

/-- For prime $p \mid M$, every $z \in a + F_p$ satisfies
$\gcd(\mathrm{val}(z - x), M) \mid$ `topFiberDist p a x`. -/
theorem gcd_val_sub_dvd_topFiberDist {M : ℕ} [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (a x : ZMod M) {z : ZMod M} (hz : z ∈ a +ᵥ stdFiber (M := M) p) :
    Nat.gcd (z - x).val M ∣ topFiberDist p a x := by
  obtain ⟨z₁, hz₁, hgz₁⟩ := exists_mem_vadd_stdFiber_gcd_eq_topFiberDist hp.pos a x
  rcases topFiberDist_dichotomy hp hpM a x with ⟨hconst, _⟩ | ⟨z₀, hz₀, _, hdvd⟩
  · rw [← hgz₁, hconst z hz, hconst z₁ hz₁]
  · rw [topFiberDist_eq_of_dichotomy_right hp.pos hz₀ hdvd]; exact hdvd z hz

theorem topFiberDist_eq_self_iff {M : ℕ} [NeZero M] {p : ℕ} (hp : 0 < p) (a x : ZMod M) :
    topFiberDist p a x = M ↔ x ∈ a +ᵥ stdFiber (M := M) p := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨z, hz, hgz⟩ := exists_mem_vadd_stdFiber_gcd_eq_topFiberDist hp a x
    have hM_dvd : M ∣ (z - x).val := by
      calc M = topFiberDist p a x := h.symm
        _ = Nat.gcd (z - x).val M := hgz.symm
        _ ∣ (z - x).val := Nat.gcd_dvd_left _ M
    exact (sub_eq_zero.mp (ZMod.val_injective M
      ((Nat.eq_zero_of_dvd_of_lt hM_dvd (val_lt _)).trans ZMod.val_zero.symm))) ▸ hz
  · exact le_antisymm (Nat.le_of_dvd (NeZero.pos M) (topFiberDist_dvd hp a x))
      (by simpa using le_topFiberDist_of_mem (x := x) hx)

/-- Whenever `(topFiberDist p a x).factorization p < M.factorization p` (prime $p \mid M$), every
$z \in a + F_p$ attains $\gcd(\mathrm{val}(z - x), M) =$ `topFiberDist p a x`. -/
theorem gcd_val_sub_eq_of_factorization_topFiberDist_lt {M : ℕ} [NeZero M] {p : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) {a x : ZMod M} (hfac : (topFiberDist p a x).factorization p < M.factorization p)
    {z : ZMod M} (hz : z ∈ a +ᵥ stdFiber (M := M) p) :
    Nat.gcd (z - x).val M = topFiberDist p a x := by
  obtain ⟨z₁, hz₁, hgz₁⟩ := exists_mem_vadd_stdFiber_gcd_eq_topFiberDist hp.pos a x
  rcases topFiberDist_dichotomy hp hpM a x with ⟨hconst, _⟩ | ⟨z₀, hz₀, hfac₀, hdvd⟩
  · rw [← hgz₁, hconst z hz, hconst z₁ hz₁]
  · rw [topFiberDist_eq_of_dichotomy_right hp.pos hz₀ hdvd, hfac₀] at hfac
    exact (Nat.lt_irrefl _ hfac).elim

/-- When $p$ is prime with $p^2 \mid M$ and `topFiberDist p a x = M / p ^ 2`, every
$z \in a + F_p$ satisfies $\gcd(\mathrm{val}(z - x), M) = M / p ^ 2$. -/
theorem gcd_val_sub_eq_of_topFiberDist_eq {M : ℕ} [NeZero M] {p : ℕ} (hp : p.Prime)
    (hp2 : p ^ 2 ∣ M) {a x : ZMod M} (hdist : topFiberDist p a x = M / p ^ 2) {z : ZMod M}
    (hz : z ∈ a +ᵥ stdFiber (M := M) p) : Nat.gcd (z - x).val M = M / p ^ 2 := by
  have hpM : p ∣ M := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2
  have h2_le : 2 ≤ M.factorization p := (hp.pow_dvd_iff_le_factorization (NeZero.ne M)).mp hp2
  have hfac : (topFiberDist p a x).factorization p < M.factorization p := by
    rw [hdist, Nat.factorization_div hp2, Finsupp.tsub_apply, hp.factorization_pow,
      Finsupp.single_eq_same]; omega
  exact hdist ▸ gcd_val_sub_eq_of_factorization_topFiberDist_lt hp hpM hfac hz

end TopFiberDist

section FiberChains

variable {M : ℕ} [NeZero M]

/-- Subset $F \subseteq \mathbb{Z}/M\mathbb{Z}$ is a *$p$-fiber chain of length $p^k$ and
multiplicity $c$* at scale $N$ rooted at $a$ if $0 < c$, $1 \le k$, $p^k \mid N$, and
`inducedWeight N (setWeight F) = c • setWeight ((a.val : ZMod N) +ᵥ grid 0 (N / p ^ k))`. -/
def IsFiberChain (N : ℕ) [NeZero N] (p k c : ℕ) (a : ZMod M) (F : Finset (ZMod M)) : Prop :=
  0 < c ∧ 1 ≤ k ∧ p ^ k ∣ N ∧
    inducedWeight N (setWeight F) =
      (c : ℤ) • setWeight ((a.val : ZMod N) +ᵥ grid (0 : ZMod N) (N / p ^ k))

theorem isFiberChain_def (N : ℕ) [NeZero N] (p k c : ℕ) (a : ZMod M) (F : Finset (ZMod M)) :
    IsFiberChain N p k c a F = (0 < c ∧ 1 ≤ k ∧ p ^ k ∣ N ∧ inducedWeight N (setWeight F) =
      (c : ℤ) • setWeight ((a.val : ZMod N) +ᵥ grid (0 : ZMod N) (N / p ^ k))) := rfl

theorem isFiberChain_iff {N : ℕ} [NeZero N] {p k c : ℕ} {a : ZMod M} {F : Finset (ZMod M)} :
    IsFiberChain N p k c a F ↔ 0 < c ∧ 1 ≤ k ∧ p ^ k ∣ N ∧ inducedWeight N (setWeight F) =
      (c : ℤ) • setWeight ((a.val : ZMod N) +ᵥ grid (0 : ZMod N) (N / p ^ k)) := Iff.rfl

/-- A $p$-fiber chain of length $p^k$ and multiplicity $c$ at scale $N$ has size $c \cdot p^k$. -/
theorem IsFiberChain.card_eq {N : ℕ} [NeZero N] {p k c : ℕ} {a : ZMod M} {F : Finset (ZMod M)}
    (hF : IsFiberChain N p k c a F) : F.card = c * p ^ k := by
  rcases hF with ⟨_, _, hpk, hw⟩
  have hsum := sum_inducedWeight N (setWeight F); rw [hw, sum_setWeight_univ] at hsum
  exact Nat.cast_injective (R := ℤ) (by
    rw [Nat.cast_mul, ← hsum]
    simp [Pi.smul_apply, card_grid (0 : ZMod N) (Nat.div_dvd_of_dvd hpk),
      Nat.div_div_self hpk (NeZero.ne N), mul_comm])

theorem IsFiberChain.nonempty {N : ℕ} [NeZero N] {p k c : ℕ} {a : ZMod M} {F : Finset (ZMod M)}
    (hF : IsFiberChain N p k c a F) : F.Nonempty := by
  rw [← Finset.card_pos, hF.card_eq]
  exact Nat.mul_pos hF.1 (Nat.pos_of_dvd_of_pos hF.2.2.1 (NeZero.pos N))

/-- For a $p$-fiber chain $F$ of length $p^k$ at scale $N \mid M$ ($p$ prime),
$\Phi_{N / p^j}(X) \mid F(X)$ for every $0 \le j < k$. -/
theorem IsFiberChain.cyclotomic_div_pow_dvd_setMaskPoly {N : ℕ} [NeZero N] {p k c : ℕ}
    (hNM : N ∣ M) (hp : p.Prime) {a : ZMod M} {F : Finset (ZMod M)}
    (hF : IsFiberChain N p k c a F) {j : ℕ} (hj : j < k) :
    Polynomial.cyclotomic (N / p ^ j) ℤ ∣ setMaskPoly F := by
  rcases hF with ⟨_, _, hpk, hw⟩
  have hpj_N : p ^ j ∣ N := (pow_dvd_pow p hj.le).trans hpk
  have hdN := Nat.div_dvd_of_dvd hpj_N; have hD_N := Nat.div_dvd_of_dvd hpk
  have hDk_pos := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpk) (pow_pos hp.pos k)
  have : NeZero (N / p ^ k) := ⟨hDk_pos.ne'⟩
  have hd_ndvd : ¬ N / p ^ j ∣ N / p ^ k := fun hdiv ↦ by
    have hmul : (N / p ^ j) * p ^ k = N * p ^ (k - j) := by
      calc (N / p ^ j) * p ^ k = ((N / p ^ j) * p ^ j) * p ^ (k - j) := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hj.le]
        _ = N * p ^ (k - j) := by rw [Nat.div_mul_cancel hpj_N]
    have h1 : N * p ^ (k - j) ≤ N := hmul ▸
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd hDk_pos hdiv)).trans_eq (Nat.div_mul_cancel hpk)
    exact (lt_mul_of_one_lt_right (NeZero.pos N)
      (Nat.one_lt_pow (Nat.sub_ne_zero_of_lt hj) hp.one_lt)).not_ge h1
  have hcyc_shift := cyclotomic_dvd_setMaskPoly_vadd hdN (a.val : ZMod N)
    ((cyclotomic_dvd_setMaskPoly_foldingTemplate_iff (M := N) hD_N hdN).mpr hd_ndvd)
  rw [foldingTemplate_def] at hcyc_shift
  rw [setMaskPoly_eq_maskPoly, ← cyclotomic_dvd_maskPoly_inducedWeight_iff hNM hdN, hw,
    maskPoly_smul, zsmul_eq_mul, ← setMaskPoly_eq_maskPoly]
  exact dvd_mul_of_dvd_right hcyc_shift _

theorem IsFiberChain.cyclotomic_dvd_setMaskPoly {N : ℕ} [NeZero N] {p k c : ℕ} (hNM : N ∣ M)
    (hp : p.Prime) {a : ZMod M} {F : Finset (ZMod M)} (hF : IsFiberChain N p k c a F) :
    Polynomial.cyclotomic N ℤ ∣ setMaskPoly F := by
  simpa using hF.cyclotomic_div_pow_dvd_setMaskPoly hNM hp hF.2.1

/-- Every $p$-fiber chain of length $p^k$ and multiplicity $c$ at scale $N \mid M$ ($p$ prime) is
$N$-fibered of multiplicity $c$ in direction $p$. -/
theorem IsFiberChain.isNFiberedWithMult {N : ℕ} [NeZero N] {p k c : ℕ} (hNM : N ∣ M)
    (hp : p.Prime) {a : ZMod M} {F : Finset (ZMod M)} (hF : IsFiberChain N p k c a F) :
    IsNFiberedWithMult N p c F := by
  rcases hF with ⟨hc, hk, hpk, hw⟩
  have hpN : p ∣ N := (dvd_pow_self p (Nat.ne_of_gt hk)).trans hpk
  refine isNFiberedWithMult_of_forall_inducedWeight_mem_zero_or hNM hp hpN hc F
    (fun y ↦ by rw [hw, Pi.smul_apply, smul_eq_mul, setWeight_apply]; split_ifs <;> simp) ?_
  intro y hy z hz; rw [hw, Pi.smul_apply, smul_eq_mul, setWeight_apply] at hy ⊢
  have hy_mem : y ∈ (a.val : ZMod N) +ᵥ grid (0 : ZMod N) (N / p ^ k) := by
    by_contra hnot; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero] at hy
    have hcz : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.mpr hc; omega
  rw [← foldingTemplate_def, vadd_foldingTemplate_eq_grid] at hy_mem ⊢
  rw [vadd_stdFiber_eq_grid hp hpN] at hz
  have hpk_eq : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
  obtain ⟨r, hr⟩ : N / p ^ k ∣ N / p := ⟨p ^ (k - 1), Nat.eq_of_mul_eq_mul_right hp.pos <| by
    calc (N / p) * p = N := Nat.div_mul_cancel hpN
      _ = (N / p ^ k) * p ^ k := (Nat.div_mul_cancel hpk).symm
      _ = ((N / p ^ k) * p ^ (k - 1)) * p := by
          conv_lhs => arg 2; rw [hpk_eq]
          rw [← mul_assoc]⟩
  have hz_mem : z ∈ grid (a.val : ZMod N) (N / p ^ k) := by
    rw [← grid_eq_of_mem (Nat.div_dvd_of_dvd hpk) hy_mem, mem_grid_iff]
    rcases mem_grid_iff.mp hz with ⟨t, rfl⟩
    exact ⟨(r : ZMod N) * t, by rw [hr, Nat.cast_mul, mul_assoc]⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hz_mem h, mul_one]

/-- Every $p$-fiber chain of length $p^k$ decomposes into $p^{k - 1}$ pairwise disjoint
$N$-fibers of multiplicity $c$. -/
theorem IsFiberChain.exists_fibers_card_eq {N : ℕ} [NeZero N] {p k c : ℕ} (hNM : N ∣ M)
    (hp : p.Prime) {a : ZMod M} {F : Finset (ZMod M)} (hF : IsFiberChain N p k c a F) :
    ∃ Fs : Finset (Finset (ZMod M)),
      Fs.card = p ^ (k - 1) ∧ (Fs : Set (Finset (ZMod M))).PairwiseDisjoint id ∧
        (∀ G ∈ Fs, IsNFiber N p c G) ∧ F = Fs.biUnion id := by
  have hk := hF.2.1; have hpN := (dvd_pow_self p (Nat.ne_of_gt hk)).trans hF.2.2.1
  rcases hF.isNFiberedWithMult hNM hp with ⟨Fs, hdisj, hfib, hEq⟩
  have hmul : Fs.card * (c * p) = p ^ (k - 1) * (c * p) := by
    rw [← IsNFiberedWithMult.card_eq_mul hNM hp hpN hdisj hfib hEq, hF.card_eq]
    calc c * p ^ k = c * (p ^ (k - 1) * p) := by rw [← pow_succ, Nat.sub_add_cancel hk]
      _ = p ^ (k - 1) * (c * p) := by ring
  exact ⟨Fs, Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hF.1 hp.pos) hmul, hdisj, hfib, hEq⟩

/-- Subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$ is *chain-fibered* of order $(p, k)$ and
multiplicity $c$ at scale $N$ if it partitions into pairwise disjoint $p$-fiber chains of length
$p^k$ and multiplicity $c$. -/
def IsChainFibered (N : ℕ) [NeZero N] (p k c : ℕ) (A : Finset (ZMod M)) : Prop :=
  ∃ Fs : Finset (Finset (ZMod M)), (Fs : Set (Finset (ZMod M))).PairwiseDisjoint id ∧
    (∀ F ∈ Fs, ∃ a : ZMod M, IsFiberChain N p k c a F) ∧ A = Fs.biUnion id

theorem isChainFibered_def (N : ℕ) [NeZero N] (p k c : ℕ) (A : Finset (ZMod M)) :
    IsChainFibered N p k c A = ∃ Fs : Finset (Finset (ZMod M)),
      (Fs : Set (Finset (ZMod M))).PairwiseDisjoint id ∧
        (∀ F ∈ Fs, ∃ a : ZMod M, IsFiberChain N p k c a F) ∧ A = Fs.biUnion id := rfl

theorem isChainFibered_iff {N : ℕ} [NeZero N] {p k c : ℕ} {A : Finset (ZMod M)} :
    IsChainFibered N p k c A ↔ ∃ Fs : Finset (Finset (ZMod M)),
      (Fs : Set (Finset (ZMod M))).PairwiseDisjoint id ∧
        (∀ F ∈ Fs, ∃ a : ZMod M, IsFiberChain N p k c a F) ∧ A = Fs.biUnion id := Iff.rfl

@[simp]
theorem isChainFibered_empty (N : ℕ) [NeZero N] (p k c : ℕ) :
    IsChainFibered N p k c (∅ : Finset (ZMod M)) :=
  ⟨∅, by simp, fun _ h ↦ absurd h (Finset.notMem_empty _), rfl⟩

theorem IsChainFibered.cyclotomic_div_pow_dvd_setMaskPoly {N : ℕ} [NeZero N] {p k c : ℕ}
    (hNM : N ∣ M) (hp : p.Prime) {A : Finset (ZMod M)} (hA : IsChainFibered N p k c A)
    {j : ℕ} (hj : j < k) : Polynomial.cyclotomic (N / p ^ j) ℤ ∣ setMaskPoly A := by
  rcases hA with ⟨Fs, hdisj, hchains, rfl⟩; rw [setMaskPoly_biUnion Fs hdisj]
  exact Finset.dvd_sum fun F hF ↦
    let ⟨_, ha⟩ := hchains F hF; ha.cyclotomic_div_pow_dvd_setMaskPoly hNM hp hj

theorem IsChainFibered.cyclotomic_dvd_setMaskPoly {N : ℕ} [NeZero N] {p k c : ℕ} (hNM : N ∣ M)
    (hp : p.Prime) {A : Finset (ZMod M)} (hA : IsChainFibered N p k c A) :
    Polynomial.cyclotomic N ℤ ∣ setMaskPoly A := by
  rcases hA with ⟨Fs, hdisj, hchains, rfl⟩; rw [setMaskPoly_biUnion Fs hdisj]
  exact Finset.dvd_sum fun F hF ↦
    let ⟨_, ha⟩ := hchains F hF; ha.cyclotomic_dvd_setMaskPoly hNM hp

/-- Every chain-fibered set of multiplicity $c$ at scale $N \mid M$ ($p$ prime) is $N$-fibered of
multiplicity $c$. -/
theorem IsChainFibered.isNFiberedWithMult {N : ℕ} [NeZero N] {p k c : ℕ} (hNM : N ∣ M)
    (hp : p.Prime) {A : Finset (ZMod M)} (hA : IsChainFibered N p k c A) :
    IsNFiberedWithMult N p c A := by
  classical
  rcases hA with ⟨Fs, hdisj, hchains, rfl⟩
  choose Gs hdisj_G hfib_G hEq_G using fun F (hF : F ∈ Fs) ↦
    let ⟨_, ha⟩ := hchains F hF; ha.isNFiberedWithMult hNM hp
  refine ⟨Fs.attach.biUnion fun F ↦ Gs F.val F.property, ?_,
    fun G hG ↦ let ⟨F, _, hGF⟩ := Finset.mem_biUnion.mp hG; hfib_G F.val F.property G hGF, ?_⟩
  · intro G₁ hG₁ G₂ hG₂ hne
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hG₁) with ⟨⟨F₁, hF₁⟩, _, hGF₁⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hG₂) with ⟨⟨F₂, hF₂⟩, _, hGF₂⟩
    rcases eq_or_ne F₁ F₂ with rfl | hF_ne
    · exact hdisj_G F₁ hF₁ hGF₁ hGF₂ hne
    · exact (hdisj hF₁ hF₂ hF_ne).mono
        ((hEq_G F₁ hF₁) ▸ Finset.subset_biUnion_of_mem id hGF₁)
        ((hEq_G F₂ hF₂) ▸ Finset.subset_biUnion_of_mem id hGF₂)
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, id_eq, Subtype.exists]
    refine ⟨fun ⟨F, hF, hxF⟩ ↦ ?_, fun ⟨G, ⟨F, hF, hGF⟩, hxG⟩ ↦
        ⟨F, hF, (hEq_G F hF) ▸ Finset.mem_biUnion.mpr ⟨G, hGF, hxG⟩⟩⟩
    rcases Finset.mem_biUnion.mp ((hEq_G F hF) ▸ hxF) with ⟨G, hGF, hxG⟩
    exact ⟨G, ⟨F, hF, hGF⟩, hxG⟩

end FiberChains

section ScaleFiberWitnesses

private lemma not_cyclotomic_dvd_of_natDegree_lt {n : ℕ} {P : Polynomial ℤ} (hP : P ≠ 0)
    (hdeg : P.natDegree < n.totient) : ¬ Polynomial.cyclotomic n ℤ ∣ P := fun h ↦ by
  have hle := (Polynomial.natDegree_le_of_dvd h hP).trans_lt hdeg
  rw [Polynomial.natDegree_cyclotomic] at hle; exact hle.false

/-- Concrete witnesses on $\mathbb{Z}/12\mathbb{Z}$ at scale $N = 6$ and $p = 2$. -/
theorem isNFiberWithMult_and_not_isNFibered_zmod_twelve :
    IsNFiberWithMult (M := 12) 6 2 2 0 ({0, 3, 6, 9} : Finset (ZMod 12)) ∧
      IsNFiberedWithMult (M := 12) 6 2 1 ({0, 1, 3, 10} : Finset (ZMod 12)) ∧
      ¬ IsTopFibered (M := 12) 2 ({0, 1, 3, 10} : Finset (ZMod 12)) ∧
      ¬ IsNFibered (M := 12) 6 2 ({0, 1} : Finset (ZMod 12)) := by
  let F : Finset (ZMod 12) := {0, 3, 6, 9}
  let F₁ : Finset (ZMod 12) := {0, 3}; let F₂ : Finset (ZMod 12) := {1, 10}
  let A : Finset (ZMod 12) := {0, 1, 3, 10}
  have hfib : ∀ (c : ℕ) (a : ZMod 12) (S : Finset (ZMod 12)), 0 < c →
      (∀ y : ZMod 6, inducedWeight 6 (setWeight S) y =
        ((c : ℤ) • setWeight ((a.val : ZMod 6) +ᵥ stdFiber (M := 6) 2)) y) →
      IsNFiberWithMult (M := 12) 6 2 c a S := fun c a S hc h ↦ ⟨hc, funext h⟩
  have hF := hfib 2 0 F (by decide) fun y ↦ by
    rw [inducedWeight_apply, sum_setWeight_filter, Pi.smul_apply, smul_eq_mul, setWeight_apply]
    fin_cases y <;> decide
  have hF₁ := hfib 1 0 F₁ (by decide) fun y ↦ by
    rw [inducedWeight_apply, sum_setWeight_filter, Pi.smul_apply, smul_eq_mul, setWeight_apply]
    fin_cases y <;> decide
  have hF₂ := hfib 1 1 F₂ (by decide) fun y ↦ by
    rw [inducedWeight_apply, sum_setWeight_filter, Pi.smul_apply, smul_eq_mul, setWeight_apply]
    fin_cases y <;> decide
  have hA : IsNFiberedWithMult (M := 12) 6 2 1 A := by
    refine ⟨{F₁, F₂}, ?_, ?_, by decide⟩
    · intro G₁ hG₁ G₂ hG₂ hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hG₁ hG₂
      rcases hG₁ with rfl | rfl <;> rcases hG₂ with rfl | rfl <;>
        first | exact (hne rfl).elim | decide
    · intro G hG; rcases Finset.mem_insert.mp hG with rfl | hG'
      · exact ⟨0, hF₁⟩
      · rw [Finset.mem_singleton.mp hG']; exact ⟨1, hF₂⟩
  have hnot_top : ¬ IsTopFibered (M := 12) 2 A := fun htop ↦ by
    have h7 : (7 : ZMod 12) ∈ grid (1 : ZMod 12) (12 / 2) := mem_grid_iff.mpr ⟨1, by decide⟩
    exact absurd (isTopFibered_iff.mp htop 1 (by decide) h7) (by decide)
  have hnot_fib : ¬ IsNFibered (M := 12) 6 2 ({0, 1} : Finset (ZMod 12)) := fun hfib' ↦ by
    have hdvd := hfib'.cyclotomic_dvd_setMaskPoly (by decide) Nat.prime_two (by decide)
    have hpoly : setMaskPoly ({0, 1} : Finset (ZMod 12)) = 1 + X := by
      rw [setMaskPoly_def, Finset.sum_insert (by decide), Finset.sum_singleton,
        show (0 : ZMod 12).val = 0 by decide, show (1 : ZMod 12).val = 1 by decide]; simp
    exact not_cyclotomic_dvd_of_natDegree_lt
      (fun h0 ↦ by have := congrArg (fun P : Polynomial ℤ ↦ P.eval 0) h0; norm_num at this)
      (by rw [add_comm, ← Polynomial.C_1, Polynomial.natDegree_X_add_C]; decide) (hpoly ▸ hdvd)
  exact ⟨hF, hA, hnot_top, hnot_fib⟩

/-- Concrete fiber-distance witnesses on $\mathbb{Z}/36\mathbb{Z}$ ($p = 2, p^2 = 4 \mid 36$). -/
theorem topFiberDist_witnesses_zmod_thirty_six :
    topFiberDist (M := 36) 2 0 0 = 36 ∧
      topFiberDist (M := 36) 2 0 9 = 9 ∧
      (∀ z ∈ (0 : ZMod 36) +ᵥ stdFiber (M := 36) 2, Nat.gcd (z - 9).val 36 = 9) ∧
      topFiberDist (M := 36) 2 0 6 = 12 := by
  have h0 : topFiberDist (M := 36) 2 0 0 = 36 :=
    (topFiberDist_eq_self_iff (by decide) 0 0).mpr
      (Finset.mem_vadd_finset.mpr ⟨0, mem_stdFiber_iff.mpr ⟨0, by decide, by simp⟩, by simp⟩)
  have h9 : topFiberDist (M := 36) 2 0 9 = 9 := by rw [topFiberDist_def]; decide
  exact ⟨h0, h9, fun z hz ↦ gcd_val_sub_eq_of_topFiberDist_eq Nat.prime_two (by decide) h9 hz,
    by rw [topFiberDist_def]; decide⟩

/-- Concrete fiber-chain witnesses on $\mathbb{Z}/36\mathbb{Z}$ at scale $N = 12$ ($p=2, k=2$). -/
theorem isFiberChain_and_not_zmod_thirty_six :
    let F : Finset (ZMod 36) := {0, 3, 18, 21}
    IsFiberChain (M := 36) 12 2 2 1 0 F ∧
      IsNFiberedWithMult (M := 36) 12 2 1 F ∧
      (Polynomial.cyclotomic 12 ℤ ∣ setMaskPoly F ∧
        Polynomial.cyclotomic 6 ℤ ∣ setMaskPoly F) ∧
      ¬ ∃ a : ZMod 36, IsFiberChain (M := 36) 12 2 2 1 a ({0, 1, 2, 3} : Finset (ZMod 36)) := by
  dsimp only; let F : Finset (ZMod 36) := {0, 3, 18, 21}
  have hchain : IsFiberChain (M := 36) 12 2 2 1 0 F := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    ext y
    rw [inducedWeight_apply, sum_setWeight_filter, Pi.smul_apply, smul_eq_mul, setWeight_apply]
    fin_cases y <;> decide
  have hnot : ¬ ∃ a : ZMod 36,
      IsFiberChain (M := 36) 12 2 2 1 a ({0, 1, 2, 3} : Finset (ZMod 36)) := by
    rintro ⟨a, ha⟩
    have hdvd := ha.cyclotomic_dvd_setMaskPoly (by decide) Nat.prime_two
    have hpoly : setMaskPoly ({0, 1, 2, 3} : Finset (ZMod 36)) = 1 + X + X ^ 2 + X ^ 3 := by
      rw [setMaskPoly_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton,
        show (0 : ZMod 36).val = 0 by decide, show (1 : ZMod 36).val = 1 by decide,
        show (2 : ZMod 36).val = 2 by decide, show (3 : ZMod 36).val = 3 by decide]; ring
    have hdeg_lt : (1 + X + X ^ 2 + X ^ 3 : Polynomial ℤ).natDegree < Nat.totient 12 := by
      have hle : (1 + X + X ^ 2 + X ^ 3 : Polynomial ℤ).natDegree ≤ 3 :=
        Polynomial.natDegree_add_le_of_degree_le
          (Polynomial.natDegree_add_le_of_degree_le
            (Polynomial.natDegree_add_le_of_degree_le (by simp) (by simp)) (by simp)) (by simp)
      exact hle.trans_lt (by decide)
    exact not_cyclotomic_dvd_of_natDegree_lt
      (fun h0 ↦ by have := congrArg (fun P : Polynomial ℤ ↦ P.eval 0) h0; norm_num at this)
      hdeg_lt (hpoly ▸ hdvd)
  exact ⟨hchain, hchain.isNFiberedWithMult (by decide) Nat.prime_two,
    ⟨hchain.cyclotomic_dvd_setMaskPoly (by decide) Nat.prime_two,
      hchain.cyclotomic_div_pow_dvd_setMaskPoly (by decide) Nat.prime_two (by decide : 1 < 2)⟩,
    hnot⟩

end ScaleFiberWitnesses

end ZMod

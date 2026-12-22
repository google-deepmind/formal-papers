module

public import PaperLib.LinearAlgebra.SesquilinearForm.HilbertForm

import PaperLib.LinearAlgebra.SesquilinearForm.SolerRieszFischer

/-!
# Archimedean Completeness and Centrality of Self-Adjoint Scalars

Shows that in any orthomodular space `(K, H, h)` over a division `*`-ring `K` admitting an
`h`-orthonormal sequence `e : ℕ → H`, the self-adjoint scalars `{s : K | star s = s}` are central
in `K` and isomorphic as a ring to `ℝ`, with positive cone `{s | star s = s} ∩ P` equal to `ℝ≥0`
and two-term positivity `star a * a + star b * b = 0 → a = 0 ∧ b = 0`.

## Main results

* `PaperLib.OrthomodularSpace.exists_central_real_starAlg`: unique central `ι : ℝ →+* K` with
  image `{s : K | star s = s}`, positivity `0 ≤ r ↔ ι r ∈ P`, and two-term positivity.

## References

* M. P. Solèr, *Characterization of Hilbert spaces by orthomodular spaces*, Commun. Algebra **23**
  (1995), 219–243, DOI `10.1080/00927879508825218`.
* A. Prestel, *On Solèr's characterization of Hilbert spaces*, Manuscripta Math. **86** (1995),
  225–238, DOI `10.1007/BF02567991`.
* S. S. Holland, Jr., *Orthomodularity in infinite dimensions: a theorem of M. Solèr*, Bull. Amer.
  Math. Soc. **32** (1995), 205–234, DOI `10.1090/S0273-0979-1995-00593-8`.
* Bert Lindenhovius, Thomas Vetterlein, *A characterisation of orthomodular spaces by Sasaki
  maps*, arXiv:2207.09148 (2022) (source licensed under CC BY 4.0).
-/

public section

open MulOpposite Order Submodule TauCeti OrthomodularSpace
open scoped OrthomodularSpace

namespace PaperLib.OrthomodularSpace

universe u v

private lemma star_mul_self_eq_zero_iff {K : Type u} [DivisionRing K] [StarRing K] {a : K} :
    star a * a = 0 ↔ a = 0 := by rw [mul_eq_zero, star_eq_zero, or_self]

private structure OrthonormalSeq {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (hom : IsOrthomodular h) where
  e : ℕ → H
  orth : Pairwise fun i j ↦ h (e i) (e j) = 0
  one : ∀ i, h (e i) (e i) = 1

section OrthonormalWrapper
variable {K : Type u} {H : Type v} [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
  {h : StarHermitianForm K H} {hom : IsOrthomodular h}

private abbrev OrthonormalSeq.space (s : OrthonormalSeq hom) :
    ClosedSubspace h hom.isAnisotropic :=
  ClosedSubspace.closure h hom.isAnisotropic (Set.range s.e)

private abbrev OrthonormalSeq.cone (s : OrthonormalSeq hom) : Set K :=
  {a : K | ∃ z ∈ s.space, h z z = a}

private lemma OrthonormalSeq.charZero (s : OrthonormalSeq hom) : CharZero K :=
  (unilateralShift_const_pairing_eq_zero hom s.e s.orth s.one).1

private lemma OrthonormalSeq.zero_mem (s : OrthonormalSeq hom) : (0 : K) ∈ s.cone :=
  (unilateralShift_const_pairing_eq_zero hom s.e s.orth s.one).2.1

private lemma OrthonormalSeq.one_mem (s : OrthonormalSeq hom) : (1 : K) ∈ s.cone :=
  (unilateralShift_const_pairing_eq_zero hom s.e s.orth s.one).2.2.1

private lemma OrthonormalSeq.add (s : OrthonormalSeq hom) {a b : K}
    (ha : a ∈ s.cone) (hb : b ∈ s.cone) : a + b ∈ s.cone :=
  (unilateralShift_const_pairing_eq_zero hom s.e s.orth s.one).2.2.2.1 a ha b hb

private lemma OrthonormalSeq.pointed (s : OrthonormalSeq hom) (a : K) :
    a ∈ s.cone ∧ -a ∈ s.cone ↔ a = 0 :=
  (unilateralShift_const_pairing_eq_zero hom s.e s.orth s.one).2.2.2.2.1 a

private lemma OrthonormalSeq.conj (s : OrthonormalSeq hom) (c : K) {a : K} (ha : a ∈ s.cone) :
    star c * a * c ∈ s.cone :=
  (unilateralShift_const_pairing_eq_zero hom s.e s.orth s.one).2.2.2.2.2.1 c a ha

private lemma OrthonormalSeq.rat_mul (s : OrthonormalSeq hom) {q : ℚ} (hq : 0 ≤ q) {a : K}
    (ha : a ∈ s.cone) : (q : K) * a ∈ s.cone :=
  (unilateralShift_const_pairing_eq_zero hom s.e s.orth s.one).2.2.2.2.2.2.1 q hq a ha

private lemma OrthonormalSeq.const_eq_zero (s : OrthonormalSeq hom) (q : H) (c : K)
    (hq : ∀ n, h (s.e n) q = c) : c = 0 :=
  (unilateralShift_const_pairing_eq_zero hom s.e s.orth s.one).2.2.2.2.2.2.2 q c hq

private lemma OrthonormalSeq.nat_mul (s : OrthonormalSeq hom) (n : ℕ) {a : K} (ha : a ∈ s.cone) :
    (n : K) * a ∈ s.cone := by
  induction n with
  | zero => simpa using s.zero_mem
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul]; exact s.add ih ha

private lemma OrthonormalSeq.rat_mem (s : OrthonormalSeq hom) {q : ℚ} (hq : 0 ≤ q) :
    (q : K) ∈ s.cone := by simpa only [mul_one] using s.rat_mul hq s.one_mem

end OrthonormalWrapper

/-! ### Archimedean Completeness and Centrality of Self-Adjoint Scalars -/

section RealCenter
variable {K : Type u} {H : Type v} [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
  {h : StarHermitianForm K H} {hom : IsOrthomodular h}

private lemma archimedean_sq (s : OrthonormalSeq hom) {t : K} (ht_sa : star t = t) (ht_ne : t ≠ 0) :
    ¬ ∀ N : ℕ, 1 - (N : K) * t ^ 2 ∈ s.cone := fun hall ↦ by
  obtain ⟨x, _, hxc, _⟩ := exists_rieszFischer_of_cone_bounded hom s.e s.orth s.one
    (fun _ ↦ t) (fun _ ↦ ht_sa) (fun _ _ ↦ rfl) fun N ↦ by
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hall N
  exact ht_ne (s.const_eq_zero x t hxc)

private lemma archimedean_nat (s : OrthonormalSeq hom) {γ : K} (hγ_sa : star γ = γ) :
    ∃ N : ℕ, γ - (N : K) ∉ s.cone := by
  by_contra hall; push Not at hall
  have hγ_ne : γ ≠ 0 := fun h0 ↦
    one_ne_zero ((s.pointed 1).mp ⟨s.one_mem, by simpa [h0] using hall 1⟩)
  have ht_sa : star γ⁻¹ = γ⁻¹ := by rw [star_inv₀, hγ_sa]
  refine archimedean_sq s ht_sa (inv_ne_zero hγ_ne) fun N ↦ ?_
  have hsq : (γ - 1) ^ 2 ∈ s.cone := by
    have hsa : star (γ - 1) = γ - 1 := by rw [star_sub, hγ_sa, star_one]
    simpa only [sq, mul_one, hsa] using s.conj (γ - 1) s.one_mem
  have hconj := s.conj γ⁻¹ (s.add (s.add hsq (hall N)) (by simpa using hall 1))
  rwa [ht_sa, show γ⁻¹ * ((γ - 1) ^ 2 + (γ - (N : K)) + (γ - 1)) * γ⁻¹ = 1 - (N : K) * (γ⁻¹) ^ 2 by
    rw [show (γ - 1) ^ 2 + (γ - (N : K)) + (γ - 1) = γ * γ - (N : K) by
      rw [sq, sub_mul, mul_sub, mul_one, one_mul]; abel,
      mul_sub, sub_mul, ← mul_assoc γ⁻¹ γ γ, inv_mul_cancel₀ hγ_ne, one_mul, mul_inv_cancel₀ hγ_ne,
      (Nat.commute_cast γ⁻¹ N).eq, mul_assoc (N : K), ← sq]] at hconj

private lemma cone_rat_sq_sub_sq (s : OrthonormalSeq hom) {q : ℚ} (hq : 0 < q) {d : K}
    (hd_sa : star d = d) (h1 : (q : K) - d ∈ s.cone) (h2 : (q : K) + d ∈ s.cone) :
    ((q ^ 2 : ℚ) : K) - d ^ 2 ∈ s.cone := by
  let _ : CharZero K := s.charZero
  let u := (q : K) + d; let v := (q : K) - d
  have hu_sa : star u = u := by dsimp only [u]; rw [star_add, star_ratCast, hd_sa]
  have hv_sa : star v = v := by dsimp only [v]; rw [star_sub, star_ratCast, hd_sa]
  have hsum := s.add (s.conj u h1) (s.conj v h2); rw [hu_sa, hv_sa] at hsum
  have hqc : Commute (q : K) d := (Rat.commute_cast d q).symm
  have hq2 : (q : K) * (q : K) = ((q ^ 2 : ℚ) : K) := by rw [← Rat.cast_mul, ← sq]
  have huv : u * v = ((q ^ 2 : ℚ) : K) - d ^ 2 := by
    dsimp only [u, v]; rw [add_mul, mul_sub, mul_sub, hqc.eq, sq d, hq2]; abel
  have hvu : v * u = ((q ^ 2 : ℚ) : K) - d ^ 2 := by
    dsimp only [u, v]; rw [sub_mul, mul_add, mul_add, hqc.eq, sq d, hq2]; abel
  rw [mul_assoc, mul_assoc, hvu, huv, ← add_mul, show u + v = ((2 * q : ℚ) : K) by
    dsimp only [u, v]; rw [← show (q : K) + (q : K) = ((2 * q : ℚ) : K) by norm_cast; ring]; abel]
    at hsum
  have hmul := s.rat_mul (by positivity : 0 ≤ (2 * q)⁻¹) hsum
  rwa [← mul_assoc, show (((2 * q)⁻¹ : ℚ) : K) * ((2 * q : ℚ) : K) = 1 by
    norm_cast; field_simp [hq.ne'], one_mul] at hmul

private lemma infinitesimal_squeeze (s : OrthonormalSeq hom) {d : K} (hd_sa : star d = d)
    (hsqz : ∀ m : ℕ, 1 ≤ m → (((m : ℚ)⁻¹ : ℚ) : K) - d ∈ s.cone ∧
      (((m : ℚ)⁻¹ : ℚ) : K) + d ∈ s.cone) : d = 0 := by
  let _ : CharZero K := s.charZero
  by_contra hd_ne; refine archimedean_sq s hd_sa hd_ne fun N ↦ ?_
  cases N with
  | zero => simpa using s.one_mem
  | succ k =>
    let m : ℕ := k + 1; have hm1 : 1 ≤ m := by omega
    have hmul := s.rat_mul (by positivity : 0 ≤ (m : ℚ) ^ 2)
      (cone_rat_sq_sub_sq s (by positivity : (0 : ℚ) < (m : ℚ)⁻¹) hd_sa
        (hsqz m hm1).1 (hsqz m hm1).2)
    have h1_m2 : 1 - ((m * m : ℕ) : K) * d ^ 2 ∈ s.cone := by
      have h1' : (((m : ℚ) ^ 2 : ℚ) : K) * ((((m : ℚ)⁻¹) ^ 2 : ℚ) : K) = 1 := by
        rw [← Rat.cast_mul, ← Rat.cast_one]; congr 1
        have hm0 : (m : ℚ) ≠ 0 := by positivity
        field_simp [hm0]
      have h2' : (((m : ℚ) ^ 2 : ℚ) : K) = ((m * m : ℕ) : K) := by
        norm_cast; exact sq m
      rwa [mul_sub, h1', h2'] at hmul
    have hd2_cone : d ^ 2 ∈ s.cone := by simpa only [sq, mul_one, hd_sa] using s.conj d s.one_mem
    have hadd := s.add h1_m2 (s.nat_mul (m * m - m) hd2_cone)
    rwa [Nat.cast_sub (Nat.le_mul_self m), sub_mul,
      show (1 - ((m * m : ℕ) : K) * d ^ 2) + (((m * m : ℕ) : K) * d ^ 2 - (m : K) * d ^ 2) =
        1 - (m : K) * d ^ 2 by abel] at hadd

private lemma sq_infinitesimal_squeeze (s : OrthonormalSeq hom) {w : K}
    (hw : ∀ q : ℚ, 0 < q → (q : K) - star w * w ∈ s.cone) : w = 0 := by
  have hsa : star (star w * w) = star w * w := by rw [star_mul, star_star]
  have hw_cone : star w * w ∈ s.cone := by simpa only [mul_one] using s.conj w s.one_mem
  exact star_mul_self_eq_zero_iff.mp <| infinitesimal_squeeze s hsa fun m _ ↦
    ⟨hw (m : ℚ)⁻¹ (by positivity), s.add (s.rat_mem (by positivity)) hw_cone⟩

private def symSubring (t : K) : Subring K where
  carrier := {x : K | star x = x ∧ ∀ u : K, u * t = t * u → u * x = x * u}
  mul_mem' {a b} ha hb := by
    have hcomm : b * a = a * b := ha.2 b (hb.2 t rfl).symm
    exact ⟨by rw [star_mul, hb.1, ha.1, hcomm], fun u hu ↦ by
      rw [← mul_assoc, ha.2 u hu, mul_assoc, hb.2 u hu, ← mul_assoc]⟩
  one_mem' := ⟨star_one K, fun _ _ ↦ by rw [mul_one, one_mul]⟩
  add_mem' {a b} ha hb :=
    ⟨by rw [star_add, ha.1, hb.1], fun u hu ↦ by rw [mul_add, add_mul, ha.2 u hu, hb.2 u hu]⟩
  zero_mem' := ⟨star_zero K, fun _ _ ↦ by rw [mul_zero, zero_mul]⟩
  neg_mem' {a} ha := ⟨by rw [star_neg, ha.1], fun u hu ↦ by rw [mul_neg, neg_mul, ha.2 u hu]⟩

private lemma coe_sub_sym {t : K} (a b : symSubring t) :
    ((a - b : symSubring t) : K) = (a : K) - (b : K) := rfl

private lemma coe_sum_sym {t : K} {ι : Type*} (F : Finset ι) (f : ι → symSubring t) :
    ((∑ j ∈ F, f j : symSubring t) : K) = ∑ j ∈ F, (f j : K) :=
  map_sum (symSubring t).subtype f F

private lemma coe_comm_sym {t : K} (a b : symSubring t) : (a : K) * (b : K) = (b : K) * (a : K) :=
  b.property.2 a.val (a.property.2 t rfl).symm

private def ratInSym [CharZero K] (t : K) : ℚ →+* symSubring t where
  toFun q := ⟨(q : K), star_ratCast q, fun u _ ↦ (Rat.commute_cast u q).eq⟩
  map_one' := Subtype.ext Rat.cast_one
  map_mul' p q := Subtype.ext (Rat.cast_mul p q)
  map_zero' := Subtype.ext Rat.cast_zero
  map_add' p q := Subtype.ext (Rat.cast_add p q)

private def sigmaT (t : K) : Set (symSubring t) :=
  {a | ∃ L : List (symSubring t), (L.map (fun c ↦ c * c)).sum = a}

private lemma sigmaT_zero (t : K) : (0 : symSubring t) ∈ sigmaT t := ⟨[], rfl⟩

private lemma sigmaT_one (t : K) : (1 : symSubring t) ∈ sigmaT t := ⟨[1], by simp⟩

private lemma sigmaT_sq (t : K) (a : symSubring t) : a * a ∈ sigmaT t := ⟨[a], by simp⟩

private lemma sigmaT_add {t : K} {a b : symSubring t} (ha : a ∈ sigmaT t) (hb : b ∈ sigmaT t) :
    a + b ∈ sigmaT t := by
  obtain ⟨L1, rfl⟩ := ha; obtain ⟨L2, rfl⟩ := hb
  exact ⟨L1 ++ L2, by rw [List.map_append, List.sum_append]⟩

private lemma sigmaT_mul {t : K} {a b : symSubring t} (ha : a ∈ sigmaT t) (hb : b ∈ sigmaT t) :
    a * b ∈ sigmaT t := by
  have hcomm : ∀ x y : symSubring t, x * y = y * x := fun x y ↦ Subtype.ext (coe_comm_sym x y)
  obtain ⟨L1, rfl⟩ := ha; obtain ⟨L2, rfl⟩ := hb
  induction L1 with
  | nil => simpa using sigmaT_zero t
  | cons c L1 ih =>
    rw [List.map_cons, List.sum_cons, add_mul]; refine sigmaT_add ⟨L2.map (c * ·), ?_⟩ ih
    clear ih; induction L2 with
    | nil => simp
    | cons d L2 ih2 =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add, ih2]
      congr 1; calc c * d * (c * d) = c * (d * c) * d := by simp only [mul_assoc]
        _ = c * c * (d * d) := by rw [hcomm d c]; simp only [mul_assoc]

private lemma sigmaT_rat [CharZero K] {t : K} {q : ℚ} (hq : 0 ≤ q) :
    ratInSym t q ∈ sigmaT t := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr hq)
  let d : ℕ := q.den
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq_eq : q = (n * d : ℕ) * ((d : ℚ)⁻¹ * (d : ℚ)⁻¹) := by
    have h1 : q = (n : ℚ) / (d : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q, hn, Int.cast_natCast]
    rw [h1, Nat.cast_mul]; field_simp [hd0]
  refine ⟨List.replicate (n * d) (ratInSym t (d : ℚ)⁻¹), ?_⟩
  rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, hq_eq, map_mul, map_natCast, map_mul]

private lemma sigmaT_subset_cone (s : OrthonormalSeq hom) {t : K} {a : symSubring t}
    (ha : a ∈ sigmaT t) : (a : K) ∈ s.cone := by
  obtain ⟨L, rfl⟩ := ha; induction L with
  | nil => simpa using s.zero_mem
  | cons c L ih =>
    rw [List.map_cons, List.sum_cons, Subring.coe_add, Subring.coe_mul]
    exact s.add (by simpa only [mul_one, c.property.1] using s.conj (c : K) s.one_mem) ih

private lemma eps_seq_bounds :
    let ε : ℕ → ℚ := Nat.rec 1 (fun _ r ↦ r - (1 / 2 : ℚ) * r ^ 2)
    ∀ n : ℕ, 0 < ε n ∧ ε n ≤ 2 / (n + 2 : ℚ) := by
  intro ε n; induction n with
  | zero => dsimp only [ε]; norm_num
  | succ n ih =>
    obtain ⟨hpos, hle⟩ := ih
    have hle1 : ε n ≤ 1 := hle.trans ((div_le_one (by positivity)).mpr (by linarith))
    have hnxt_eq : ε (n + 1) = ε n * (1 - (1 / 2 : ℚ) * ε n) := by
      change ε n - (1 / 2 : ℚ) * ε n ^ 2 = _; ring
    refine ⟨by rw [hnxt_eq]; nlinarith, ?_⟩
    let b : ℚ := 2 / (n + 2 : ℚ)
    have hb_le1 : b ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hmono : ε (n + 1) ≤ b - (1 / 2 : ℚ) * b ^ 2 := by
      change ε n - (1 / 2 : ℚ) * ε n ^ 2 ≤ b - (1 / 2 : ℚ) * b ^ 2
      nlinarith [show (b - (1 / 2 : ℚ) * b ^ 2) - (ε n - (1 / 2 : ℚ) * ε n ^ 2) =
        (b - ε n) * (1 - (1 / 2 : ℚ) * (b + ε n)) by ring]
    refine hmono.trans ?_; dsimp only [b]
    rw [show ((n + 1 : ℕ) : ℚ) + 2 = (n : ℚ) + 3 by push_cast; ring, div_pow, ← sub_nonneg,
      show 2 / ((n : ℚ) + 3) - (2 / ((n : ℚ) + 2) - 1 / 2 * (2 ^ 2 / ((n : ℚ) + 2) ^ 2)) =
        2 / (((n : ℚ) + 3) * ((n : ℚ) + 2) ^ 2) by field_simp; ring]
    positivity


private lemma cone_total_selfAdjoint (s : OrthonormalSeq hom) {t : K} (ht_sa : star t = t) :
    t ∈ s.cone ∨ -t ∈ s.cone := by
  let _ : CharZero K := s.charZero
  let _ : CommRing (symSubring t) :=
    { (inferInstance : Ring (symSubring t)) with
      mul_comm := fun a b ↦ Subtype.ext (coe_comm_sym a b) }
  have h1t2_ne : 1 + t ^ 2 ≠ 0 := fun h0 ↦ one_ne_zero ((s.pointed 1).mp
    ⟨s.one_mem, eq_neg_of_add_eq_zero_right h0 ▸
      by simpa only [sq, mul_one, ht_sa] using s.conj t s.one_mem⟩)
  let tR : symSubring t := ⟨t, ht_sa, fun _ hu ↦ hu⟩
  let wR : symSubring t := ⟨(1 + t ^ 2)⁻¹, by rw [star_inv₀, star_add, star_one, sq, star_mul,
    ht_sa, ← sq], fun u (hu : Commute u t) ↦
      ((Commute.one_right u).add_right (hu.pow_right 2)).inv_right₀.eq⟩
  have hwR_mul : wR * (1 + tR ^ 2) = 1 := Subtype.ext (inv_mul_cancel₀ h1t2_ne)
  let vR : symSubring t := tR * wR; let xR : symSubring t := vR * vR
  let yR : symSubring t := 1 - xR; have hxR_sig : xR ∈ sigmaT t := sigmaT_sq t vR
  have hyR_sig : yR ∈ sigmaT t := by
    rw [show yR = wR * wR + (tR * wR) * (tR * wR) + (tR ^ 2 * wR) * (tR ^ 2 * wR) by
      calc yR = (1 - (wR * (1 + tR ^ 2)) ^ 2) +
          (wR * wR + (tR * wR) * (tR * wR) + (tR ^ 2 * wR) * (tR ^ 2 * wR)) := by
            change 1 - (tR * wR) * (tR * wR) = _; ring
        _ = _ := by rw [hwR_mul, one_pow, sub_self, zero_add]]
    exact sigmaT_add (sigmaT_add (sigmaT_sq t wR) (sigmaT_sq t (tR * wR)))
      (sigmaT_sq t (tR ^ 2 * wR))
  let halfR : symSubring t := ratInSym t (1 / 2)
  have h2half : 2 * halfR = 1 := by
    rw [show (2 : symSubring t) = ratInSym t 2 from (map_ofNat (ratInSym t) 2).symm, ← map_mul]
    norm_num
  have hhalf_sig : halfR ∈ sigmaT t := sigmaT_rat (by norm_num)
  have hquart_sig : halfR * halfR ∈ sigmaT t := sigmaT_sq t halfR
  let pR : ℕ → symSubring t := Nat.rec 0 (fun _ p ↦ p + halfR * (xR - p * p))
  let qR : ℕ → symSubring t := Nat.rec 1 (fun _ q ↦ q - halfR * (q * q - xR))
  have hpq_sig : ∀ n, pR n ∈ sigmaT t ∧ 1 - pR n ∈ sigmaT t ∧ xR - pR n * pR n ∈ sigmaT t ∧
      qR n ∈ sigmaT t ∧ 1 - qR n ∈ sigmaT t ∧ qR n * qR n - xR ∈ sigmaT t := fun n ↦ by
    induction n with
    | zero =>
      change (0 : symSubring t) ∈ _ ∧ 1 - 0 ∈ _ ∧ xR - 0 * 0 ∈ _ ∧
        1 ∈ _ ∧ 1 - 1 ∈ _ ∧ 1 * 1 - xR ∈ _
      simp only [sub_zero, mul_zero, mul_one, sub_self]
      exact ⟨sigmaT_zero t, sigmaT_one t, hxR_sig, sigmaT_one t, sigmaT_zero t, hyR_sig⟩
    | succ n ih =>
      obtain ⟨hp, h1p, hxp, hq, h1q, hqx⟩ := ih
      refine ⟨sigmaT_add hp (sigmaT_mul hhalf_sig hxp), ?_, ?_, ?_, ?_, ?_⟩
      · rw [show 1 - pR (n + 1) = halfR * yR + halfR * ((1 - pR n) * (1 - pR n)) by
          calc 1 - (pR n + halfR * (xR - pR n * pR n)) = (1 - 2 * halfR) * (1 - pR n) +
              (halfR * (1 - xR) + halfR * ((1 - pR n) * (1 - pR n))) := by ring
            _ = _ := by rw [h2half, sub_self, zero_mul, zero_add]]
        exact sigmaT_add (sigmaT_mul hhalf_sig hyR_sig) (sigmaT_mul hhalf_sig (sigmaT_sq t _))
      · rw [show xR - pR (n + 1) * pR (n + 1) = (xR - pR n * pR n) *
            ((halfR * halfR) * yR + (halfR * halfR) * ((1 - pR n) * (1 - pR n)) +
              halfR * (1 - pR n)) by
          calc xR - (pR n + halfR * (xR - pR n * pR n)) * (pR n + halfR * (xR - pR n * pR n))
              = (1 - 2 * halfR) * ((xR - pR n * pR n) * (1 + halfR - halfR * pR n)) +
                  (xR - pR n * pR n) * ((halfR * halfR) * (1 - xR) +
                    (halfR * halfR) * ((1 - pR n) * (1 - pR n)) + halfR * (1 - pR n)) := by ring
            _ = _ := by rw [h2half, sub_self, zero_mul, zero_add]]
        exact sigmaT_mul hxp (sigmaT_add (sigmaT_add (sigmaT_mul hquart_sig hyR_sig)
          (sigmaT_mul hquart_sig (sigmaT_sq t _))) (sigmaT_mul hhalf_sig h1p))
      · rw [show qR (n + 1) = halfR * xR + halfR * (qR n * (1 + (1 - qR n))) by
          calc qR n - halfR * (qR n * qR n - xR)
              = (1 - 2 * halfR) * qR n + (halfR * xR + halfR * (qR n * (1 + (1 - qR n)))) := by ring
            _ = _ := by rw [h2half, sub_self, zero_mul, zero_add]]
        exact sigmaT_add (sigmaT_mul hhalf_sig hxR_sig)
          (sigmaT_mul hhalf_sig (sigmaT_mul hq (sigmaT_add (sigmaT_one t) h1q)))
      · rw [show 1 - qR (n + 1) = (1 - qR n) + halfR * (qR n * qR n - xR) by
          change 1 - (qR n - halfR * (qR n * qR n - xR)) = _; ring]
        exact sigmaT_add h1q (sigmaT_mul hhalf_sig hqx)
      · rw [show qR (n + 1) * qR (n + 1) - xR = (qR n * qR n - xR) * (1 - qR n) +
            (halfR * halfR) * ((qR n * qR n - xR) * (qR n * qR n - xR)) by
          calc (qR n - halfR * (qR n * qR n - xR)) * (qR n - halfR * (qR n * qR n - xR)) - xR
              = (1 - 2 * halfR) * ((qR n * qR n - xR) * qR n) + ((qR n * qR n - xR) * (1 - qR n) +
                  (halfR * halfR) * ((qR n * qR n - xR) * (qR n * qR n - xR))) := by ring
            _ = _ := by rw [h2half, sub_self, zero_mul, zero_add]]
        exact sigmaT_add (sigmaT_mul hqx h1q) (sigmaT_mul hquart_sig (sigmaT_sq t _))
  have hqp_sig : ∀ k n m, k = n + m → qR n - pR m ∈ sigmaT t := fun k ↦ by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro n m _; cases n with
      | zero => exact (hpq_sig m).2.1
      | succ n => cases m with
        | zero => change qR (n + 1) - 0 ∈ sigmaT t; rw [sub_zero]; exact (hpq_sig (n + 1)).2.2.2.1
        | succ m =>
          rw [show qR (n + 1) - pR (m + 1) =
              halfR * ((qR n - pR m) * ((1 - qR n) + (1 - pR m))) by
            calc (qR n - halfR * (qR n * qR n - xR)) - (pR m + halfR * (xR - pR m * pR m))
                = (1 - 2 * halfR) * (qR n - pR m) +
                    halfR * ((qR n - pR m) * ((1 - qR n) + (1 - pR m))) := by ring
              _ = _ := by rw [h2half, sub_self, zero_mul, zero_add]]
          exact sigmaT_mul hhalf_sig (sigmaT_mul (ih (n + m) (by omega) n m rfl)
            (sigmaT_add (hpq_sig n).2.2.2.2.1 (hpq_sig m).2.1))
  let ε : ℕ → ℚ := Nat.rec 1 (fun _ r ↦ r - (1 / 2 : ℚ) * r ^ 2)
  have heps_qp : ∀ n, ratInSym t (ε n) - (qR n - pR n) ∈ sigmaT t := fun n ↦ by
    induction n with
    | zero =>
      change ratInSym t 1 - (1 - 0) ∈ sigmaT t
      rw [map_one, sub_zero, sub_self]; exact sigmaT_zero t
    | succ n ih =>
      have he_step : ratInSym t (ε (n + 1)) =
          ratInSym t (ε n) - halfR * (ratInSym t (ε n) * ratInSym t (ε n)) := by
        change ratInSym t (ε n - (1 / 2 : ℚ) * ε n ^ 2) = _; rw [map_sub, map_mul, sq, map_mul]
      have h21e : ratInSym t (2 * (1 - ε n)) = 2 * (1 - ratInSym t (ε n)) := by
        rw [map_mul, map_sub, map_one, map_ofNat]
      rw [show ratInSym t (ε (n + 1)) - (qR (n + 1) - pR (n + 1)) =
          halfR * ((ratInSym t (ε n) - (qR n - pR n)) *
            (ratInSym t (2 * (1 - ε n)) + (ratInSym t (ε n) - (qR n - pR n)))) +
            (qR n - pR n) * pR n by
        rw [he_step, h21e]
        calc (ratInSym t (ε n) - halfR * (ratInSym t (ε n) * ratInSym t (ε n))) -
              ((qR n - halfR * (qR n * qR n - xR)) - (pR n + halfR * (xR - pR n * pR n)))
            = (1 - 2 * halfR) * (ratInSym t (ε n) - (qR n - pR n) - (qR n - pR n) * pR n) +
                (halfR * ((ratInSym t (ε n) - (qR n - pR n)) *
                  (2 * (1 - ratInSym t (ε n)) + (ratInSym t (ε n) - (qR n - pR n)))) +
                  (qR n - pR n) * pR n) := by ring
          _ = _ := by rw [h2half, sub_self, zero_mul, zero_add]]
      have hle1 : ε n ≤ 1 :=
        (eps_seq_bounds n).2.trans ((div_le_one (by positivity)).mpr (by linarith))
      exact sigmaT_add (sigmaT_mul hhalf_sig (sigmaT_mul ih
        (sigmaT_add (sigmaT_rat (by linarith)) ih)))
        (sigmaT_mul (hqp_sig (n + n) n n rfl) (hpq_sig n).1)
  choose B_raw hB_raw using fun n ↦ sigmaT_mul hhalf_sig (hpq_sig n).2.2.1
  let nextSt (st : ℕ × symSubring t × List (symSubring t)) :
      ℕ × symSubring t × List (symSubring t) :=
    match st.2.2 with | [] => (st.1 + 1, 0, B_raw (st.1 + 1)) | y :: ys => (st.1, y, ys)
  let state : ℕ → ℕ × symSubring t × List (symSubring t) :=
    Nat.rec (0, 0, B_raw 0) (fun _ ↦ nextSt)
  let cR : ℕ → symSubring t := fun k ↦ (state k).2.1
  have hico_one : ∀ k : ℕ, ∑ j ∈ Finset.Ico k (k + 1), cR j * cR j = cR k * cR k := fun k ↦
    Finset.sum_eq_single k (fun j hj _ ↦ by rw [Finset.mem_Ico] at hj; omega)
      (fun hk ↦ (hk (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).elim)
  have hrun : ∀ (L : List (symSubring t)) (k n : ℕ) (x : symSubring t),
      state k = (n, x, L) → state (k + 1 + L.length) = (n + 1, 0, B_raw (n + 1)) ∧
        ∑ j ∈ Finset.Ico k (k + 1 + L.length), cR j * cR j =
          x * x + (L.map (fun c ↦ c * c)).sum := by
    intro L; induction L with
    | nil =>
      intro k n x hst; refine ⟨by change nextSt (state k) = _; rw [hst], ?_⟩
      rw [List.length_nil, Nat.add_zero, hico_one, List.map_nil, List.sum_nil, add_zero]
      have hck : cR k = x := by dsimp only [cR]; rw [hst]
      rw [hck]
    | cons y ys ih =>
      intro k n x hst
      obtain ⟨hend, hsum_ys⟩ := ih (k + 1) n y (by change nextSt (state k) = _; rw [hst])
      rw [show k + 1 + (y :: ys).length = (k + 1) + 1 + ys.length by rw [List.length_cons]; omega]
      refine ⟨hend, ?_⟩
      rw [← Finset.sum_Ico_consecutive _ (by omega : k ≤ k + 1) (by omega), hico_one, hsum_ys,
        List.map_cons, List.sum_cons]
      have hck : cR k = x := by dsimp only [cR]; rw [hst]
      rw [hck]
  let mBd : ℕ → ℕ := Nat.rec 0 (fun n m ↦ m + 1 + (B_raw n).length)
  have hmBd_prop : ∀ N, state (mBd N) = (N, 0, B_raw N) ∧
      ∑ j ∈ Finset.range (mBd N), cR j * cR j = pR N ∧ N ≤ mBd N := fun N ↦ by
    induction N with
    | zero => exact ⟨rfl, rfl, le_rfl⟩
    | succ N ih =>
      obtain ⟨hst, hsum, hle⟩ := ih; obtain ⟨hst', hblk⟩ := hrun (B_raw N) (mBd N) N 0 hst
      refine ⟨hst', ?_, by change N + 1 ≤ mBd N + 1 + (B_raw N).length; omega⟩
      change ∑ j ∈ Finset.range (mBd N + 1 + (B_raw N).length), cR j * cR j =
        pR N + halfR * (xR - pR N * pR N)
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : mBd N ≤ mBd N + 1 + (B_raw N).length),
        hsum, hblk, zero_mul, zero_add, hB_raw N]
  have hsum_sig : ∀ F : Finset ℕ, ∑ j ∈ F, cR j * cR j ∈ sigmaT t := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => simpa using sigmaT_zero t
    | insert j F hj ih => rw [Finset.sum_insert hj]; exact sigmaT_add (sigmaT_sq t (cR j)) ih
  have htail_sig : ∀ N K_idx,
      ratInSym t (ε N) - ∑ j ∈ Finset.Ico (mBd N) K_idx, cR j * cR j ∈ sigmaT t :=
    fun N K_idx ↦ by
      let M := max N K_idx
      have hNM : mBd N ≤ mBd M := (monotone_nat_of_le_succ fun n ↦ by
        change mBd n ≤ mBd n + 1 + (B_raw n).length; omega) (le_max_left N K_idx)
      have hKM : K_idx ≤ mBd M := (le_max_right N K_idx).trans (hmBd_prop M).2.2
      have hsplit : pR M - pR N = (∑ j ∈ Finset.Ico (mBd N) (max (mBd N) K_idx), cR j * cR j) +
          ∑ j ∈ Finset.Ico (max (mBd N) K_idx) (mBd M), cR j * cR j := by
        have htot := Finset.sum_range_add_sum_Ico (fun j ↦ cR j * cR j) hNM
        rw [(hmBd_prop N).2.1, (hmBd_prop M).2.1] at htot
        rw [← eq_sub_of_add_eq' htot,
          Finset.sum_Ico_consecutive _ (le_max_left _ _) (max_le hNM hKM)]
      have hIco_eq : Finset.Ico (mBd N) K_idx = Finset.Ico (mBd N) (max (mBd N) K_idx) := by
        by_cases hle : mBd N ≤ K_idx; · rw [max_eq_right hle]
        · rw [Finset.Ico_eq_empty (by omega), max_eq_left (by omega), Finset.Ico_self]
      rw [hIco_eq, show ratInSym t (ε N) -
          ∑ j ∈ Finset.Ico (mBd N) (max (mBd N) K_idx), cR j * cR j =
          (ratInSym t (ε N) - (qR N - pR N)) + (qR N - pR M) +
            ∑ j ∈ Finset.Ico (max (mBd N) K_idx) (mBd M), cR j * cR j by
        calc _ = (ratInSym t (ε N) - (qR N - pR N)) + (qR N - pR M) +
              ((pR M - pR N) - ∑ j ∈ Finset.Ico (mBd N) (max (mBd N) K_idx), cR j * cR j) := by abel
          _ = _ := by rw [hsplit, add_sub_cancel_left]]
      exact sigmaT_add (sigmaT_add (heps_qp N) (hqp_sig (N + M) N M rfl)) (hsum_sig _)
  let cK : ℕ → K := fun k ↦ (cR k : K)
  have hcK_sa : ∀ k, star (cK k) = cK k := fun k ↦ (cR k).property.1
  have hcK_comm : ∀ j k, cK j * cK k = cK k * cK j := fun j k ↦ coe_comm_sym (cR j) (cR k)
  have hcK_bdd : ∀ K_idx, 1 - ∑ j ∈ Finset.range K_idx, cK j ^ 2 ∈ s.cone := fun K_idx ↦ by
    have h0 := sigmaT_subset_cone s (htail_sig 0 K_idx)
    have hcast : ((ratInSym t (ε 0) - ∑ j ∈ Finset.Ico (mBd 0) K_idx, cR j * cR j :
        symSubring t) : K) = 1 - ∑ j ∈ Finset.range K_idx, cK j ^ 2 := by
      change ((ratInSym t 1 - ∑ j ∈ Finset.Ico 0 K_idx, cR j * cR j : symSubring t) : K) = _
      rw [map_one, Nat.Ico_zero_eq_range, coe_sub_sym, OneMemClass.coe_one, coe_sum_sym]
      exact congrArg (1 - ·) (Finset.sum_congr rfl fun j _ ↦ by rw [Subring.coe_mul, sq])
    rwa [hcast] at h0
  obtain ⟨z, hz_F1, hz_pair, _, _, _⟩ :=
    exists_rieszFischer_of_cone_bounded hom s.e s.orth s.one cK hcK_sa hcK_comm hcK_bdd
  let α : K := h z z; have hα_sa : star α = α := h.star_apply z z
  have hα_cone : α ∈ s.cone := ⟨z, hz_F1, rfl⟩
  have htail_z_of : ∀ (N : ℕ) {δ : ℚ}, ε N ≤ δ ^ 2 → ∀ K_idx,
      ((δ ^ 2 : ℚ) : K) - ∑ j ∈ Finset.Ico (mBd N) K_idx, cK j ^ 2 ∈ s.cone :=
    fun N {δ} heps_le K_idx ↦ by
      have h0 := sigmaT_subset_cone s
        (sigmaT_add (sigmaT_rat (sub_nonneg.mpr heps_le)) (htail_sig N K_idx))
      have hcast : ((ratInSym t (δ ^ 2 - ε N) +
          (ratInSym t (ε N) - ∑ j ∈ Finset.Ico (mBd N) K_idx, cR j * cR j) : symSubring t) : K) =
          ((δ ^ 2 : ℚ) : K) - ∑ j ∈ Finset.Ico (mBd N) K_idx, cK j ^ 2 := by
        rw [← add_sub_assoc, ← map_add, sub_add_cancel, coe_sub_sym, coe_sum_sym]
        exact congrArg (((δ ^ 2 : ℚ) : K) - ·)
          (Finset.sum_congr rfl fun j _ ↦ by rw [Subring.coe_mul, sq])
      rwa [hcast] at h0
  have hcomm_contr : ∀ d : symSubring t, 1 - d * d ∈ sigmaT t → α * (d : K) = (d : K) * α :=
    fun d hd1 ↦ sub_eq_zero.mp <| sq_infinitesimal_squeeze s fun q hq ↦ by
      let m : ℚ := min 1 q; have hm_pos : 0 < m := lt_min zero_lt_one hq
      have hm_le1 : m ≤ 1 := min_le_left 1 q; have hm_leq : m ≤ q := min_le_right 1 q
      let δ : ℚ := m / 8; have hδ_pos : 0 < δ := by positivity
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ ^ 2)
      have heps_le : ε N ≤ δ ^ 2 := (eps_seq_bounds N).2.trans <|
        (div_le_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ (by positivity)).mp hN])
      obtain ⟨hRN_F1, hzz_RN, _, hb_RN⟩ := rieszFischer_tail_bound hom s.e s.orth s.one
        cK hcK_sa hcK_comm hz_F1 hz_pair (mBd N) hδ_pos (htail_z_of N heps_le)
      let RN : H := z - ∑ j ∈ Finset.range (mBd N), op (cK j) • s.e j
      let cdK : ℕ → K := fun k ↦ ((cR k * d : symSubring t) : K)
      have hcdK_sa : ∀ k, star (cdK k) = cdK k := fun k ↦ (cR k * d).property.1
      have hcdK_comm : ∀ j k, cdK j * cdK k = cdK k * cdK j := fun j k ↦
        coe_comm_sym (cR j * d) (cR k * d)
      have htail_zd : ∀ K_idx, ((δ ^ 2 : ℚ) : K) -
          ∑ j ∈ Finset.Ico (mBd N) K_idx, cdK j ^ 2 ∈ s.cone := fun K_idx ↦ by
        have h0 := sigmaT_subset_cone s
          (sigmaT_add (sigmaT_rat (sub_nonneg.mpr heps_le))
            (sigmaT_add (sigmaT_mul (sigmaT_rat (eps_seq_bounds N).1.le) hd1)
              (sigmaT_mul (sigmaT_sq t d) (htail_sig N K_idx))))
        have halg : ratInSym t (δ ^ 2 - ε N) + (ratInSym t (ε N) * (1 - d * d) +
            (d * d) * (ratInSym t (ε N) - ∑ j ∈ Finset.Ico (mBd N) K_idx, cR j * cR j)) =
            ratInSym t (δ ^ 2) - ∑ j ∈ Finset.Ico (mBd N) K_idx, (cR j * d) * (cR j * d) := by
          have hd_sum : (d * d) * ∑ j ∈ Finset.Ico (mBd N) K_idx, cR j * cR j =
              ∑ j ∈ Finset.Ico (mBd N) K_idx, (cR j * d) * (cR j * d) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          calc _ = (ratInSym t (δ ^ 2 - ε N) + ratInSym t (ε N)) -
                (d * d) * ∑ j ∈ Finset.Ico (mBd N) K_idx, cR j * cR j := by ring
            _ = _ := by rw [← map_add, sub_add_cancel, hd_sum]
        rw [halg] at h0
        have hcast : ((ratInSym t (δ ^ 2) -
            ∑ j ∈ Finset.Ico (mBd N) K_idx, (cR j * d) * (cR j * d) : symSubring t) : K) =
            ((δ ^ 2 : ℚ) : K) - ∑ j ∈ Finset.Ico (mBd N) K_idx, cdK j ^ 2 := by
          rw [coe_sub_sym, coe_sum_sym]
          exact congrArg (((δ ^ 2 : ℚ) : K) - ·)
            (Finset.sum_congr rfl fun j _ ↦ by rw [Subring.coe_mul, sq])
        rwa [hcast] at h0
      obtain ⟨_, _, _, hb_zd⟩ := rieszFischer_tail_bound hom s.e s.orth s.one
        cdK hcdK_sa hcdK_comm (s.space.toSubmodule.smul_mem _ hz_F1)
        (fun k ↦ by rw [h.op_smul_right, hz_pair k]; rfl) (mBd N) hδ_pos htail_zd
      rw [show op (d : K) • z - ∑ j ∈ Finset.range (mBd N), op (cdK j) • s.e j = op (d : K) • RN by
        dsimp only [RN]; rw [smul_sub, Finset.smul_sum]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, ← op_mul]; dsimp only [cdK, cK]
        rw [Subring.coe_mul, coe_comm_sym (cR j) d]] at hb_zd
      let r : ℚ := 16 * δ ^ 2; have hr_pos : 0 < r := by positivity
      let z1 : K := h RN (op (d : K) • RN)
      have hgs1 := gram_schmidt_cone_bound hom s.e s.orth s.one hRN_F1
        (s.space.toSubmodule.smul_mem _ hRN_F1) hr_pos hb_RN hb_zd
      have hgs2 := gram_schmidt_cone_bound hom s.e s.orth s.one
        (s.space.toSubmodule.smul_mem _ hRN_F1) hRN_F1 hr_pos hb_zd hb_RN
      rw [show star (h (op (d : K) • RN) RN) * h (op (d : K) • RN) RN = z1 * star z1 by
        rw [← h.star_apply RN (op (d : K) • RN), star_star]] at hgs2
      have hpN_eq : ∑ j ∈ Finset.range (mBd N), cK j ^ 2 = (pR N : K) := by
        rw [← (hmBd_prop N).2.1, coe_sum_sym]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Subring.coe_mul, sq]
      have hcomm_eq : α * (d : K) - (d : K) * α = z1 - star z1 := by
        have hz1_eq : z1 = h RN RN * (d : K) := h.op_smul_right RN RN (d : K)
        have hsz1_eq : star z1 = (d : K) * h RN RN := by
          rw [hz1_eq, star_mul, d.property.1, h.star_apply]
        change h z z * (d : K) - (d : K) * h z z = z1 - star z1
        rw [hsz1_eq, hz1_eq, hzz_RN, hpN_eq]
        change ((pR N : K) + h RN RN) * (d : K) - (d : K) * ((pR N : K) + h RN RN) = _
        rw [add_mul, mul_add, coe_comm_sym (pR N) d]; abel
      have hs_anti : star (z1 + star z1) * (z1 + star z1) ∈ s.cone := by
        simpa only [mul_one] using s.conj (z1 + star z1) s.one_mem
      have hcomb4 := s.add (s.add (s.nat_mul 2 hgs1) (s.nat_mul 2 hgs2)) hs_anti
      rw [Nat.cast_ofNat] at hcomb4
      rw [show (2 : K) * (((r ^ 2 : ℚ) : K) - star z1 * z1) +
          (2 : K) * (((r ^ 2 : ℚ) : K) - z1 * star z1) + star (z1 + star z1) * (z1 + star z1) =
          ((1024 * δ ^ 4 : ℚ) : K) -
            star (α * (d : K) - (d : K) * α) * (α * (d : K) - (d : K) * α) by
        rw [hcomm_eq]
        have hr4 : (2 : K) * ((r ^ 2 : ℚ) : K) + (2 : K) * ((r ^ 2 : ℚ) : K) =
            ((1024 * δ ^ 4 : ℚ) : K) := by
          dsimp only [r]; rw [show (2 : K) = ((2 : ℚ) : K) by norm_num]; norm_cast; ring
        rw [star_sub, star_add, star_star, mul_sub, mul_sub, sub_mul, add_mul, mul_sub, mul_sub,
          mul_add, mul_add, two_mul (star z1 * z1), two_mul (z1 * star z1), ← hr4]; abel] at hcomb4
      have hq_ge : 1024 * δ ^ 4 ≤ q := by
        dsimp only [δ]
        have hm2 : m ^ 2 ≤ m := by nlinarith
        have hm4 : m ^ 4 ≤ m := by rw [show m ^ 4 = m ^ 2 * m ^ 2 by ring]; nlinarith
        rw [show 1024 * (m / 8) ^ 4 = (1 / 4 : ℚ) * m ^ 4 by ring]; linarith
      have hfin_add := s.add (s.rat_mem (sub_nonneg.mpr hq_ge)) hcomb4
      have hfin_id : ((q - 1024 * δ ^ 4 : ℚ) : K) +
          (((1024 * δ ^ 4 : ℚ) : K) -
            star (α * (d : K) - (d : K) * α) * (α * (d : K) - (d : K) * α)) =
          (q : K) - star (α * (d : K) - (d : K) * α) * (α * (d : K) - (d : K) * α) := by
        rw [Rat.cast_sub]; abel
      rwa [hfin_id] at hfin_add
  have hα_v : α * (vR : K) = (vR : K) * α := hcomm_contr vR hyR_sig
  have hα_sig_mul : ∀ a b : symSubring t, a ∈ sigmaT t → b ∈ sigmaT t → a + b = 1 →
      ∀ r : K, star r = r → r ∈ s.cone →
        (∀ c : symSubring t, 1 - c * c ∈ sigmaT t → r * (c : K) = (c : K) * r) →
        (a : K) * r ∈ s.cone :=
    fun a b ⟨La, hLa⟩ hb hab r _ hr_cone hrc ↦ by
      have hall_c : ∀ c ∈ La, 1 - c * c ∈ sigmaT t := fun c hc ↦ by
        obtain ⟨L2a, L2b, rfl⟩ := List.append_of_mem hc
        rw [show (1 : symSubring t) - c * c =
            (L2a.map (fun x ↦ x * x)).sum + (L2b.map (fun x ↦ x * x)).sum + b by
          rw [← hab, ← hLa]; simp only [List.map_append, List.sum_append, List.map_cons,
            List.sum_cons]; ring]
        exact sigmaT_add (sigmaT_add ⟨L2a, rfl⟩ ⟨L2b, rfl⟩) hb
      suffices hL : ∀ L : List (symSubring t), (∀ c ∈ L, 1 - c * c ∈ sigmaT t) →
          (((L.map (fun x ↦ x * x)).sum : symSubring t) : K) * r ∈ s.cone from hLa ▸ hL La hall_c
      intro L hL_c; induction L with
      | nil => simpa using s.zero_mem
      | cons c L ih =>
        rw [List.map_cons, List.sum_cons, Subring.coe_add, Subring.coe_mul, add_mul]
        have hterm : (c : K) * (c : K) * r = star (c : K) * r * (c : K) := by
          rw [c.property.1, mul_assoc (c : K) (c : K) r, mul_assoc (c : K) r (c : K),
            hrc c (hL_c c List.mem_cons_self)]
        rw [hterm]; exact s.add (s.conj (c : K) hr_cone)
          (ih fun d hd ↦ hL_c d (List.mem_cons_of_mem c hd))
  have hα2_eq : α ^ 2 = (xR : K) := sub_eq_zero.mp <| infinitesimal_squeeze s
    (by rw [star_sub, sq, star_mul, hα_sa, ← sq, xR.property.1]) fun m hm1 ↦ by
      let δ : ℚ := 1 / (64 * (m : ℚ)); have hδ_pos : 0 < δ := by positivity
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ ^ 2)
      have heps_le : ε N ≤ δ ^ 2 := (eps_seq_bounds N).2.trans <|
        (div_le_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ (by positivity)).mp hN])
      obtain ⟨_, hzz_RN, hrN_cone, hb_RN⟩ := rieszFischer_tail_bound hom s.e s.orth s.one
        cK hcK_sa hcK_comm hz_F1 hz_pair (mBd N) hδ_pos (htail_z_of N heps_le)
      let rN : K := h (z - ∑ j ∈ Finset.range (mBd N), op (cK j) • s.e j)
        (z - ∑ j ∈ Finset.range (mBd N), op (cK j) • s.e j)
      have hrN_sa : star rN = rN := h.star_apply _ _
      have hpN_eq : ∑ j ∈ Finset.range (mBd N), cK j ^ 2 = (pR N : K) := by
        rw [← (hmBd_prop N).2.1, coe_sum_sym]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Subring.coe_mul, sq]
      have hα_split : α = (pR N : K) + rN := by change h z z = _; rw [hzz_RN, hpN_eq]
      have hrN_comm : ∀ c : symSubring t, 1 - c * c ∈ sigmaT t → rN * (c : K) = (c : K) * rN :=
        fun c hc1 ↦ by
          rw [eq_sub_of_add_eq' hα_split.symm, sub_mul, mul_sub, hcomm_contr c hc1,
            coe_comm_sym (pR N) c]
      have hpN_1_cone : 1 - pR N * pR N ∈ sigmaT t := by
        rw [show (1 : symSubring t) - pR N * pR N = (1 - pR N) * (1 + pR N) by ring]
        exact sigmaT_mul (hpq_sig N).2.1 (sigmaT_add (sigmaT_one t) (hpq_sig N).1)
      have hpN_rN : (pR N : K) * rN ∈ s.cone :=
        hα_sig_mul (pR N) (1 - pR N) (hpq_sig N).1 (hpq_sig N).2.1 (by ring)
          rN hrN_sa hrN_cone hrN_comm
      have h1pN_rN : ((1 - pR N : symSubring t) : K) * rN ∈ s.cone :=
        hα_sig_mul (1 - pR N) (pR N) (hpq_sig N).2.1 (hpq_sig N).1 (by ring)
          rN hrN_sa hrN_cone hrN_comm
      have hrN2_cone : rN ^ 2 ∈ s.cone := by
        simpa only [sq, mul_one, hrN_sa] using s.conj rN s.one_mem
      have hα2_sub_p2 : α ^ 2 - (pR N : K) ^ 2 = (2 : ℕ) * ((pR N : K) * rN) + rN ^ 2 := by
        rw [hα_split, sq ((pR N : K) + rN), add_mul, mul_add, mul_add, ← sq (pR N : K), ← sq rN,
          hrN_comm (pR N) hpN_1_cone]; push_cast; rw [two_mul]; abel
      have hlow_α : α ^ 2 - (pR N : K) ^ 2 ∈ s.cone := by
        rw [hα2_sub_p2]; exact s.add (s.nat_mul 2 hpN_rN) hrN2_cone
      have h16_pNrN : ((16 * δ ^ 2 : ℚ) : K) - (pR N : K) * rN ∈ s.cone := by
        have hs := s.add hb_RN h1pN_rN
        have hid : (((16 * δ ^ 2 : ℚ) : K) - rN) + ((1 - pR N : symSubring t) : K) * rN =
            ((16 * δ ^ 2 : ℚ) : K) - (pR N : K) * rN := by
          rw [coe_sub_sym, OneMemClass.coe_one, sub_mul, one_mul]; abel
        rwa [hid] at hs
      have h16_rN2 := cone_rat_sq_sub_sq s (by positivity) hrN_sa hb_RN
        (s.add (s.rat_mem (by positivity)) hrN_cone)
      have hhigh_α : ((32 * δ ^ 2 + 256 * δ ^ 4 : ℚ) : K) - (α ^ 2 - (pR N : K) ^ 2) ∈ s.cone := by
        have hs := s.add (s.nat_mul 2 h16_pNrN) h16_rN2
        rwa [show ((2 : ℕ) : K) * (((16 * δ ^ 2 : ℚ) : K) - (pR N : K) * rN) +
            ((((16 * δ ^ 2) ^ 2 : ℚ) : K) - rN ^ 2) =
            ((32 * δ ^ 2 + 256 * δ ^ 4 : ℚ) : K) - (α ^ 2 - (pR N : K) ^ 2) by
          rw [hα2_sub_p2, mul_sub, ← show ((2 : ℕ) : K) * ((16 * δ ^ 2 : ℚ) : K) +
            (((16 * δ ^ 2) ^ 2 : ℚ) : K) = ((32 * δ ^ 2 + 256 * δ ^ 4 : ℚ) : K) by
              rw [show ((2 : ℕ) : K) = ((2 : ℚ) : K) by norm_num]; norm_cast; ring]; abel] at hs
      have hxp_cone : (xR : K) - (pR N : K) ^ 2 ∈ s.cone := by
        simpa only [coe_sub_sym, Subring.coe_mul, sq] using sigmaT_subset_cone s (hpq_sig N).2.2.1
      have hqx_cone : (qR N : K) ^ 2 - (xR : K) ∈ s.cone := by
        simpa only [coe_sub_sym, Subring.coe_mul, sq] using
          sigmaT_subset_cone s (hpq_sig N).2.2.2.2.2
      have h2d_q2p2 : ((2 * δ ^ 2 : ℚ) : K) - ((qR N : K) ^ 2 - (pR N : K) ^ 2) ∈ s.cone := by
        have h2_qp : 2 - (qR N + pR N) ∈ sigmaT t := by
          rw [show (2 : symSubring t) - (qR N + pR N) = (1 - qR N) + (1 - pR N) by ring]
          exact sigmaT_add (hpq_sig N).2.2.2.2.1 (hpq_sig N).2.1
        have h2e_sig : ratInSym t (2 * δ ^ 2) - (qR N * qR N - pR N * pR N) ∈ sigmaT t := by
          have h1 : ratInSym t (2 * δ ^ 2) =
              ratInSym t (2 * (δ ^ 2 - ε N)) + ratInSym t 2 * ratInSym t (ε N) := by
            rw [← map_mul, ← map_add]; congr 1; ring
          rw [show ratInSym t (2 * δ ^ 2) - (qR N * qR N - pR N * pR N) =
              ratInSym t (2 * (δ ^ 2 - ε N)) + ratInSym t 2 * (ratInSym t (ε N) - (qR N - pR N)) +
                (qR N - pR N) * (2 - (qR N + pR N)) by
            rw [h1, map_ofNat]; ring]
          exact sigmaT_add (sigmaT_add (sigmaT_rat (by linarith))
            (sigmaT_mul (sigmaT_rat (by norm_num)) (heps_qp N)))
            (sigmaT_mul (hqp_sig (N + N) N N rfl) h2_qp)
        have h0 := sigmaT_subset_cone s h2e_sig
        have hcast : ((ratInSym t (2 * δ ^ 2) - (qR N * qR N - pR N * pR N) : symSubring t) : K) =
            ((2 * δ ^ 2 : ℚ) : K) - ((qR N : K) ^ 2 - (pR N : K) ^ 2) := by
          rw [coe_sub_sym, coe_sub_sym, Subring.coe_mul, Subring.coe_mul,
            ← sq (qR N : K), ← sq (pR N : K)]
          rfl
        rwa [hcast] at h0
      have hm_ge1 : (1 : ℚ) ≤ (m : ℚ) := Nat.one_le_cast.mpr hm1
      refine ⟨?_, ?_⟩
      · have hb1 : (32 * δ ^ 2 + 256 * δ ^ 4 : ℚ) ≤ (m : ℚ)⁻¹ := by
          dsimp only [δ]
          rw [show 32 * (1 / (64 * (m : ℚ))) ^ 2 + 256 * (1 / (64 * (m : ℚ))) ^ 4 =
              (m : ℚ)⁻¹ * (1 / (128 * (m : ℚ)) + 1 / (65536 * (m : ℚ) ^ 3)) by field_simp; ring]
          refine mul_le_of_le_one_right (by positivity) ?_
          have h1' : 1 / (128 * (m : ℚ)) ≤ 1 / 128 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
          have hm3 : (1 : ℚ) ≤ (m : ℚ) ^ 3 := one_le_pow₀ hm_ge1
          have h2' : 1 / (65536 * (m : ℚ) ^ 3) ≤ 1 / 65536 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
          linarith
        have hs := s.add (s.add (s.rat_mem (sub_nonneg.mpr hb1)) hhigh_α) hxp_cone
        have hid : (((m : ℚ)⁻¹ - (32 * δ ^ 2 + 256 * δ ^ 4) : ℚ) : K) +
            (((32 * δ ^ 2 + 256 * δ ^ 4 : ℚ) : K) - (α ^ 2 - (pR N : K) ^ 2)) +
            ((xR : K) - (pR N : K) ^ 2) = (((m : ℚ)⁻¹ : ℚ) : K) - (α ^ 2 - (xR : K)) := by
          rw [Rat.cast_sub]; abel
        rwa [hid] at hs
      · have hb2 : 2 * δ ^ 2 ≤ (m : ℚ)⁻¹ := by
          dsimp only [δ]
          rw [show 2 * (1 / (64 * (m : ℚ))) ^ 2 = (m : ℚ)⁻¹ * (1 / (2048 * (m : ℚ))) by
            field_simp; ring]
          exact mul_le_of_le_one_right (by positivity)
            ((div_le_one (by positivity)).mpr (by linarith))
        have hs := s.add (s.add (s.add (s.rat_mem (sub_nonneg.mpr hb2)) h2d_q2p2) hqx_cone) hlow_α
        have hid : (((m : ℚ)⁻¹ - 2 * δ ^ 2 : ℚ) : K) +
            (((2 * δ ^ 2 : ℚ) : K) - ((qR N : K) ^ 2 - (pR N : K) ^ 2)) +
            ((qR N : K) ^ 2 - (xR : K)) + (α ^ 2 - (pR N : K) ^ 2) =
            (((m : ℚ)⁻¹ : ℚ) : K) + (α ^ 2 - (xR : K)) := by rw [Rat.cast_sub]; abel
        rwa [hid] at hs
  have hprod0 : (α - (vR : K)) * (α + (vR : K)) = 0 := by
    rw [sub_mul, mul_add, mul_add, hα_v, ← sq α, hα2_eq,
      show (xR : K) = (vR : K) * (vR : K) from rfl]; abel
  have ht_recover : t = (vR : K) + star t * (vR : K) * t := by
    have ht_id : tR = vR + tR * vR * tR := by
      calc tR = tR * (wR * (1 + tR ^ 2)) := by rw [hwR_mul, mul_one]
        _ = vR + tR * vR * tR := by dsimp only [vR]; ring
    simpa only [Subring.coe_add, Subring.coe_mul, ht_sa] using congrArg Subtype.val ht_id
  rcases mul_eq_zero.mp hprod0 with hpos | hneg
  · left; rw [ht_recover, ← sub_eq_zero.mp hpos]; exact s.add hα_cone (s.conj t hα_cone)
  · right
    have hv_neg : (vR : K) = -α := eq_neg_of_add_eq_zero_right hneg
    have hnt : -t = α + star t * α * t := by
      conv_lhs => rw [ht_recover]
      rw [hv_neg, mul_neg, neg_mul, neg_add, neg_neg, neg_neg]
    rw [hnt]; exact s.add hα_cone (s.conj t hα_cone)

private lemma real_ringHom_eq_id (f : ℝ →+* ℝ) : f = RingHom.id ℝ := by
  ext x; change f x = x
  have hmono : Monotone f := fun a b hab ↦ by
    have hsub : f b - f a = f (Real.sqrt (b - a)) * f (Real.sqrt (b - a)) := by
      rw [← map_sub, ← map_mul, Real.mul_self_sqrt (sub_nonneg.mpr hab)]
    linarith [mul_self_nonneg (f (Real.sqrt (b - a)))]
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt; linarith [hmono hq2.le, map_ratCast f q]
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt; linarith [hmono hq1.le, map_ratCast f q]

end RealCenter

/-- **Archimedean completeness and centrality of self-adjoint scalars**: if `e : ℕ → H` is an
`h`-orthonormal sequence in an orthomodular space `(K, H, h)`, there exists a unique ring
homomorphism `ι : ℝ →+* K` whose image is `{s : K | star s = s}`, and `ι` is central, maps `ℝ≥0`
onto `{s | star s = s} ∩ P`, and witnesses two-term positivity `star a * a + star b * b = 0 →
a = 0 ∧ b = 0`. -/
theorem exists_central_real_starAlg {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (hom : IsOrthomodular h) (e : ℕ → H)
    (he_orth : Pairwise fun i j ↦ h (e i) (e j) = 0) (he_one : ∀ i, h (e i) (e i) = 1) :
    (let P : Set K :=
      {a : K | ∃ z ∈ ClosedSubspace.closure h hom.isAnisotropic (Set.range e), h z z = a}
    ∃! ι : ℝ →+* K, (∀ s : K, star s = s ↔ ∃ r : ℝ, ι r = s) ∧
      (∀ r : ℝ, ∀ a : K, ι r * a = a * ι r) ∧ (∀ r : ℝ, 0 ≤ r ↔ ι r ∈ P) ∧
      (∀ a b : K, star a * a + star b * b = 0 → a = 0 ∧ b = 0)) := by
  let os : OrthonormalSeq hom := ⟨e, he_orth, he_one⟩
  let _ : CharZero K := os.charZero; let P := os.cone
  let S : AddSubgroup K := {
    carrier := {s : K | star s = s}
    add_mem' := fun {a b} ha hb ↦ by change star (a + b) = _; rw [star_add, ha, hb]
    zero_mem' := star_zero K
    neg_mem' := fun {a} ha ↦ by change star (-a) = _; rw [star_neg, ha]
  }
  let ratS (q : ℚ) : S := ⟨(q : K), star_ratCast q⟩
  let ratMulS (q : ℚ) (s : S) : S := ⟨(q : K) * s.val,
    show star ((q : K) * s.val) = (q : K) * s.val by
      rw [star_mul, s.property, star_ratCast, (Rat.commute_cast s.val q).eq]⟩
  let conjS (u : K) (s : S) : S := ⟨star u * s.val * u,
    show star (star u * s.val * u) = star u * s.val * u by
      rw [star_mul, star_mul, star_star, s.property, mul_assoc]⟩
  let sqS (s : S) : S := ⟨s.val ^ 2,
    show star (s.val ^ 2) = s.val ^ 2 by rw [sq, star_mul, s.property, ← sq]⟩
  let cut (s : S) : Set ℝ := (Rat.cast : ℚ → ℝ) '' {q : ℚ | s.val - (q : K) ∈ P}
  have hcut_bdd : ∀ s : S, BddAbove (cut s) := fun s ↦ by
    obtain ⟨N, hN⟩ := archimedean_nat os s.property
    refine ⟨(N : ℝ), ?_⟩; rintro _ ⟨q, hq, rfl⟩; by_contra hgt; push Not at hgt
    have hqN : (N : ℚ) ≤ q := by exact_mod_cast hgt.le
    have hadd := os.add hq (os.rat_mem (sub_nonneg.mpr hqN))
    exact hN ((show (s.val - (q : K)) + ((q - (N : ℚ) : ℚ) : K) = s.val - (N : K) by
      push_cast; abel) ▸ hadd)
  have hcut_ne : ∀ s : S, (cut s).Nonempty := fun s ↦ by
    obtain ⟨M, hM⟩ := archimedean_nat os (-s).property
    rcases cone_total_selfAdjoint os
      (show star ((-s).val - (M : K)) = (-s).val - (M : K) by
        rw [star_sub, (-s).property, star_natCast])
      with hbad | hok
    · exact (hM hbad).elim
    · refine ⟨((-(M : ℚ) : ℚ) : ℝ), -(M : ℚ), ?_, rfl⟩
      change s.val - ((-(M : ℚ) : ℚ) : K) ∈ P
      rwa [← show -((-s).val - (M : K)) = s.val - ((-(M : ℚ) : ℚ) : K) by
        change -(-s.val - (M : K)) = _; push_cast; abel]
  let ρ : S → ℝ := fun s ↦ sSup (cut s)
  have hlt_ρ : ∀ (s : S) (q : ℚ), (q : ℝ) < ρ s → s.val - (q : K) ∈ P := fun s q hlt ↦ by
    obtain ⟨_, ⟨q', hq'P, rfl⟩, hqq'⟩ := exists_lt_of_lt_csSup (hcut_ne s) hlt
    have hle : q ≤ q' := by exact_mod_cast hqq'.le
    have hadd := os.add hq'P (os.rat_mem (sub_nonneg.mpr hle))
    rwa [show (s.val - (q' : K)) + ((q' - q : ℚ) : K) = s.val - (q : K) by push_cast; abel] at hadd
  have hρ_lt : ∀ (s : S) (q : ℚ), ρ s < (q : ℝ) → (q : K) - s.val ∈ P := fun s q hgt ↦ by
    rcases cone_total_selfAdjoint os
      (show star (s.val - (q : K)) = s.val - (q : K) by
        rw [star_sub, s.property, star_ratCast]) with h1 | h2
    · exact (hgt.not_ge (le_csSup (hcut_bdd s) ⟨q, h1, rfl⟩)).elim
    · rwa [neg_sub] at h2
  have hρ_eq_of : ∀ (s : S) (r : ℝ),
      (∀ q : ℚ, (q : ℝ) < r → s.val - (q : K) ∈ P) →
      (∀ q : ℚ, r < (q : ℝ) → (q : K) - s.val ∈ P) → ρ s = r := fun s r hlo hhi ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      exact (le_csSup (hcut_bdd s) ⟨q, hlo q hq2, rfl⟩).not_gt hq1
    · obtain ⟨q₁, hq₁, hq₂⟩ := exists_rat_btwn hgt; obtain ⟨q₂, hq₂', hq₃⟩ := exists_rat_btwn hq₂
      have hsum := os.add (hhi q₁ hq₁) (hlt_ρ s q₂ hq₃)
      rw [show ((q₁ : K) - s.val) + (s.val - (q₂ : K)) = -(((q₂ - q₁ : ℚ) : K)) by push_cast; abel]
        at hsum
      have hqd : 0 < q₂ - q₁ := sub_pos.mpr (by exact_mod_cast hq₂')
      exact hqd.ne' (Rat.cast_eq_zero.mp ((os.pointed _).mp ⟨os.rat_mem hqd.le, hsum⟩))
  have hρ_cone_iff : ∀ s : S, s.val ∈ P ↔ 0 ≤ ρ s := fun s ↦ by
    refine ⟨fun hsP ↦ le_csSup (hcut_bdd s) ⟨0, by simpa using hsP, Rat.cast_zero⟩, fun h0 ↦ ?_⟩
    rcases lt_or_eq_of_le h0 with hpos | heq0
    · simpa using hlt_ρ s 0 (by simpa using hpos)
    · have hs0 : s.val = 0 := infinitesimal_squeeze os s.property fun m _ ↦ by
        have hm_pos : (0 : ℝ) < ((m : ℚ)⁻¹ : ℚ) := by positivity
        refine ⟨hρ_lt s (m : ℚ)⁻¹ (by linarith), ?_⟩
        have hneg_lt : ((-(m : ℚ)⁻¹ : ℚ) : ℝ) < ρ s := by rw [← heq0, Rat.cast_neg]; linarith
        have h2 := hlt_ρ s (-(m : ℚ)⁻¹) hneg_lt
        rwa [Rat.cast_neg, sub_neg_eq_add, add_comm] at h2
      rw [hs0]; exact os.zero_mem
  have hρ_add : ∀ s₁ s₂ : S, ρ (s₁ + s₂) = ρ s₁ + ρ s₂ := fun s₁ s₂ ↦
    hρ_eq_of (s₁ + s₂) (ρ s₁ + ρ s₂)
      (fun q hlt ↦ by
        let gap := (ρ s₁ + ρ s₂ - (q : ℝ)) / 2
        obtain ⟨p₁, hp₁_lo, hp₁_hi⟩ :=
          exists_rat_btwn (show ρ s₁ - gap < ρ s₁ by dsimp [gap]; linarith)
        have hp₂_lt : ((q - p₁ : ℚ) : ℝ) < ρ s₂ := by push_cast; dsimp [gap] at *; linarith
        have hc := os.add (hlt_ρ s₁ p₁ hp₁_hi) (hlt_ρ s₂ (q - p₁) hp₂_lt)
        rwa [show (s₁.val - (p₁ : K)) + (s₂.val - ((q - p₁ : ℚ) : K)) = (s₁ + s₂).val - (q : K) by
          change _ = (s₁.val + s₂.val) - _; push_cast; abel] at hc)
      (fun q hgt ↦ by
        let gap := ((q : ℝ) - (ρ s₁ + ρ s₂)) / 2
        obtain ⟨p₁, hp₁_lo, hp₁_hi⟩ :=
          exists_rat_btwn (show ρ s₁ < ρ s₁ + gap by dsimp [gap]; linarith)
        have hp₂_gt : ρ s₂ < ((q - p₁ : ℚ) : ℝ) := by push_cast; dsimp [gap] at *; linarith
        have hc := os.add (hρ_lt s₁ p₁ hp₁_lo) (hρ_lt s₂ (q - p₁) hp₂_gt)
        rwa [show ((p₁ : K) - s₁.val) + (((q - p₁ : ℚ) : K) - s₂.val) = (q : K) - (s₁ + s₂).val by
          change _ = _ - (s₁.val + s₂.val); push_cast; abel] at hc)
  let ρHom : S →+ ℝ := {
    toFun := ρ
    map_zero' := by have := hρ_add 0 0; rw [add_zero] at this; linarith
    map_add' := hρ_add
  }
  have hρ_inj : Function.Injective ρHom := fun s₁ s₂ heq ↦ Subtype.ext <| sub_eq_zero.mp <|
    (os.pointed (s₁.val - s₂.val)).mp
      ⟨(hρ_cone_iff (s₁ - s₂)).mpr (by change 0 ≤ ρHom (s₁ - s₂); rw [map_sub, heq, sub_self]),
       by rw [show -(s₁.val - s₂.val) = (s₂ - s₁).val by change _ = s₂.val - s₁.val; abel]
          exact (hρ_cone_iff (s₂ - s₁)).mpr (by change 0 ≤ ρHom _; rw [map_sub, heq, sub_self])⟩
  have hρ_rat : ∀ (q : ℚ) (s : S), ρHom (ratMulS q s) = (q : ℝ) * ρHom s := fun q s ↦ by
    let d : ℕ := q.den
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
    have hq_eq : (d : K) * (q : K) = (q.num : K) := by
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hrat : (d : ℚ) * q = (q.num : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den q]
        exact mul_div_cancel₀ _ hd0
      exact_mod_cast hrat
    have hd_eq : (d : ℤ) • ratMulS q s = q.num • s := Subtype.ext <| by
      change (d : ℤ) • ((q : K) * s.val) = q.num • s.val
      rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, Int.cast_natCast, hq_eq]
    have hmap := congrArg ρHom hd_eq
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast] at hmap
    calc ρHom (ratMulS q s) = ((d : ℝ) * ρHom (ratMulS q s)) / (d : ℝ) :=
          (mul_div_cancel_left₀ _ hd_pos.ne').symm
      _ = (q : ℝ) * ρHom s := by
          rw [hmap, mul_div_right_comm, ← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div,
            Rat.num_div_den]
  have hρ_rat_one : ∀ q : ℚ, ρHom (ratS q) = (q : ℝ) := fun q ↦ by
    have h1 : ρHom (ratS 1) = 1 := hρ_eq_of (ratS 1) 1
      (fun p hp ↦ by
        have hp' : p ≤ 1 := by exact_mod_cast hp.le
        simpa [P, ratS, Rat.cast_sub] using os.rat_mem (sub_nonneg.mpr hp'))
      (fun p hp ↦ by
        have hp' : 1 ≤ p := by exact_mod_cast hp.le
        simpa [P, ratS, Rat.cast_sub] using os.rat_mem (sub_nonneg.mpr hp'))
    have heq : ratMulS q (ratS 1) = ratS q := Subtype.ext <| by
      change (q : K) * ((1 : ℚ) : K) = (q : K); rw [Rat.cast_one, mul_one]
    rw [← heq, hρ_rat, h1, mul_one]
  have hρ_surj_nonneg : ∀ r : ℝ, 0 ≤ r → ∃ s : S, ρHom s = r := fun r hr ↦ by
    obtain ⟨M_nat, hM_gt⟩ := exists_nat_gt r
    let M : ℕ := M_nat + 1; have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    let r' : ℝ := r / (M : ℝ) ^ 2; have hr'_0 : 0 ≤ r' := by positivity
    have hr'_1 : r' ≤ 1 := (div_le_one (by positivity)).mpr <| by
      dsimp only [M]; push_cast
      have hge1 : (1 : ℝ) ≤ (M_nat : ℝ) + 1 := by linarith
      nlinarith
    have hstep : ∀ (n : ℕ) (rem : ℝ), 0 ≤ rem → ∃ q : ℚ,
        0 ≤ q ∧ (q : ℝ) ≤ Real.sqrt rem ∧ rem - (q : ℝ) ^ 2 ≤ 2 * Real.sqrt rem / (n + 2 : ℝ) :=
      fun n rem hrem ↦ by
        by_cases hpos : 0 < rem
        · have hsq_pos : 0 < Real.sqrt rem := Real.sqrt_pos.mpr hpos
          obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (max_lt hsq_pos
            (sub_lt_self _ (by positivity : (0 : ℝ) < 1 / (n + 2 : ℝ))))
          have hq0 : (0 : ℝ) ≤ (q : ℝ) := (le_max_left _ _).trans hq_lo.le
          have hq_sub : Real.sqrt rem - (q : ℝ) ≤ 1 / (n + 2 : ℝ) := by
            linarith [(le_max_right 0 (Real.sqrt rem - 1 / (n + 2 : ℝ))).trans hq_lo.le]
          refine ⟨q, by exact_mod_cast hq0, hq_hi.le, ?_⟩
          rw [show rem - (q : ℝ) ^ 2 = (Real.sqrt rem - (q : ℝ)) * (Real.sqrt rem + (q : ℝ)) by
            nlinarith [Real.sq_sqrt hrem]]
          calc (Real.sqrt rem - (q : ℝ)) * (Real.sqrt rem + (q : ℝ))
              ≤ (1 / (n + 2 : ℝ)) * (2 * Real.sqrt rem) :=
                mul_le_mul hq_sub (by linarith) (by positivity) (by positivity)
            _ = 2 * Real.sqrt rem / (n + 2 : ℝ) := by ring
        · have hr0 : rem = 0 := le_antisymm (not_lt.mp hpos) hrem
          subst hr0; exact ⟨0, le_rfl, by simp, by simp⟩
    let stepPair : ℕ → {rem : ℝ // 0 ≤ rem ∧ rem ≤ 1} →
        ℚ × {rem : ℝ // 0 ≤ rem ∧ rem ≤ 1} := fun n ⟨rem, h0, h1⟩ ↦
      let q := Classical.choose (hstep n rem h0)
      have hspec := Classical.choose_spec (hstep n rem h0)
      ⟨q, ⟨rem - (q : ℝ) ^ 2, by
        have := mul_self_le_mul_self (by exact_mod_cast hspec.1) hspec.2.1
        rw [Real.mul_self_sqrt h0] at this; linarith, by nlinarith⟩⟩
    let seq : ℕ → {rem : ℝ // 0 ≤ rem ∧ rem ≤ 1} :=
      Nat.rec ⟨r', hr'_0, hr'_1⟩ (fun n st ↦ (stepPair n st).2)
    let q_seq : ℕ → ℚ := fun n ↦ (stepPair n (seq n)).1
    have hseq_sum : ∀ N, (∑ j ∈ Finset.range N, (q_seq j : ℝ) ^ 2) + (seq N).val = r' := fun N ↦ by
      induction N with
      | zero => simp [seq]
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have : (seq (N + 1)).val = (seq N).val - (q_seq N : ℝ) ^ 2 := rfl
        linarith
    have hseq_bound : ∀ n, (seq (n + 1)).val ≤ 2 / (n + 2 : ℝ) := fun n ↦ by
      have hspec := (Classical.choose_spec (hstep n (seq n).val (seq n).property.1)).2.2
      have hsq1 : Real.sqrt (seq n).val ≤ 1 := Real.sqrt_le_one.mpr (seq n).property.2
      exact hspec.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    let cK : ℕ → K := fun n ↦ (q_seq n : K)
    have hcK_sa : ∀ n, star (cK n) = cK n := fun _ ↦ star_ratCast _
    have hcK_comm : ∀ m n, cK m * cK n = cK n * cK m := fun _ _ ↦ by
      dsimp only [cK]; norm_cast; ring
    have hcK_bdd : ∀ N, 1 - ∑ j ∈ Finset.range N, cK j ^ 2 ∈ P := fun N ↦ by
      have hq_le1 : ∑ j ∈ Finset.range N, q_seq j ^ 2 ≤ 1 := by
        have hreal : ((∑ j ∈ Finset.range N, q_seq j ^ 2 : ℚ) : ℝ) ≤ 1 := by
          push_cast; linarith [hseq_sum N, (seq N).property.1]
        exact_mod_cast hreal
      have hc := os.rat_mem (sub_nonneg.mpr hq_le1)
      rwa [show ((1 - ∑ j ∈ Finset.range N, q_seq j ^ 2 : ℚ) : K) =
          1 - ∑ j ∈ Finset.range N, cK j ^ 2 by push_cast; rfl] at hc
    obtain ⟨x, hxE, hxc, _, _, _⟩ :=
      exists_rieszFischer_of_cone_bounded hom os.e os.orth os.one cK hcK_sa hcK_comm hcK_bdd
    let sx : S := ⟨h x x, h.star_apply x x⟩
    have hρ_sx : ρHom sx = r' := by
      by_contra hne
      obtain ⟨δ, hδ0, hδ_lt⟩ := exists_rat_btwn (show (0 : ℝ) < Real.sqrt (|ρHom sx - r'| / 34) by
        have := abs_pos.mpr (sub_ne_zero.mpr hne); positivity)
      have hδ_rat : 0 < δ := by exact_mod_cast hδ0
      have hδ2_lt : 34 * (δ : ℝ) ^ 2 < |ρHom sx - r'| := by
        have hsq := mul_self_lt_mul_self hδ0.le hδ_lt
        rw [Real.mul_self_sqrt (by positivity)] at hsq; nlinarith
      obtain ⟨N_0, hN_0⟩ := exists_nat_gt (2 / (δ : ℝ) ^ 2); let N := N_0 + 1
      have hrem_le : (seq N).val ≤ (δ : ℝ) ^ 2 := (hseq_bound N_0).trans <|
        (div_le_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ (by positivity)).mp hN_0])
      have htail_q : ∀ K_idx, ((δ ^ 2 : ℚ) : K) - ∑ j ∈ Finset.Ico N K_idx, cK j ^ 2 ∈ P :=
        fun K_idx ↦ by
          have hq_le : ∑ j ∈ Finset.Ico N K_idx, q_seq j ^ 2 ≤ δ ^ 2 := by
            by_cases hNK : N ≤ K_idx
            · have hreal : ((∑ j ∈ Finset.Ico N K_idx, q_seq j ^ 2 : ℚ) : ℝ) ≤ (δ : ℝ) ^ 2 := by
                have := Finset.sum_range_add_sum_Ico (fun j ↦ (q_seq j : ℝ) ^ 2) hNK
                push_cast; linarith [hseq_sum N, hseq_sum K_idx, (seq K_idx).property.1]
              exact_mod_cast hreal
            · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
          have hc := os.rat_mem (sub_nonneg.mpr hq_le)
          rwa [show ((δ ^ 2 - ∑ j ∈ Finset.Ico N K_idx, q_seq j ^ 2 : ℚ) : K) =
              ((δ ^ 2 : ℚ) : K) - ∑ j ∈ Finset.Ico N K_idx, cK j ^ 2 by push_cast; rfl] at hc
      obtain ⟨_, hxx_N, hrem_P, h16_rem⟩ := rieszFischer_tail_bound hom os.e os.orth os.one
        cK hcK_sa hcK_comm hxE hxc N hδ_rat htail_q
      let rem_x : H := x - ∑ j ∈ Finset.range N, op (cK j) • os.e j
      let s_rem : S := ⟨h rem_x rem_x, h.star_apply rem_x rem_x⟩
      have hρ_rem_lo : 0 ≤ ρHom s_rem := (hρ_cone_iff s_rem).mp hrem_P
      have hρ_rem_hi : ρHom s_rem ≤ 16 * (δ : ℝ) ^ 2 := by
        have h0_le : 0 ≤ ρHom (ratS (16 * δ ^ 2) - s_rem) := (hρ_cone_iff _).mp h16_rem
        rw [map_sub, hρ_rat_one] at h0_le; push_cast at h0_le; linarith
      have hsx_eq : sx = ratS (∑ j ∈ Finset.range N, q_seq j ^ 2) + s_rem := Subtype.ext <| by
        change h x x = ((∑ j ∈ Finset.range N, q_seq j ^ 2 : ℚ) : K) + s_rem.val
        rw [hxx_N]; congr 1; push_cast; rfl
      have hρ_part : ρHom sx = (∑ j ∈ Finset.range N, (q_seq j : ℝ) ^ 2) + ρHom s_rem := by
        rw [hsx_eq, map_add, hρ_rat_one]; push_cast; rfl
      have habs_le : |ρHom sx - r'| ≤ 17 * (δ : ℝ) ^ 2 := by
        rw [abs_le]; constructor <;> linarith [hseq_sum N, (seq N).property.1, sq_nonneg (δ : ℝ)]
      linarith [sq_pos_of_pos hδ0]
    let qM : ℚ := (M : ℚ) ^ 2
    refine ⟨ratMulS qM sx, ?_⟩
    rw [hρ_rat qM sx, hρ_sx]; dsimp only [qM, r']; push_cast
    exact mul_div_cancel₀ r (pow_ne_zero 2 hM_pos.ne')
  have hρ_surj : Function.Surjective ρHom := fun r ↦ by
    rcases le_total 0 r with hr | hr; · exact hρ_surj_nonneg r hr
    · obtain ⟨s, hs⟩ := hρ_surj_nonneg (-r) (by linarith)
      exact ⟨-s, by rw [map_neg, hs, neg_neg]⟩
  let ρEquiv : S ≃+ ℝ := AddEquiv.ofBijective ρHom ⟨hρ_inj, hρ_surj⟩
  let ιS : ℝ ≃+ S := ρEquiv.symm
  have hρ_ιS : ∀ r : ℝ, ρHom (ιS r) = r := ρEquiv.apply_symm_apply
  have hρ_ιS' : ∀ r : ℝ, ρ (ιS r) = r := hρ_ιS
  have hιS_ρ : ∀ s : S, ιS (ρHom s) = s := ρEquiv.symm_apply_apply
  have hρ_conj : ∀ (s : S) (u : K), ρHom (conjS u s) = ρHom s * ρHom (conjS u (ratS 1)) :=
    fun s u ↦ by
      by_cases hu0 : u = 0
      · have h1 : conjS u s = 0 :=
          Subtype.ext (by change star u * s.val * u = 0; rw [hu0, mul_zero])
        have h2 : conjS u (ratS 1) = 0 :=
          Subtype.ext (by change star u * _ * u = 0; rw [hu0, mul_zero])
        rw [h1, h2, map_zero, mul_zero]
      · let su := conjS u (ratS 1)
        have hsu_nn : 0 ≤ ρHom su := (hρ_cone_iff su).mp <| by
          change star u * ((1 : ℚ) : K) * u ∈ P; simpa [P] using os.conj u os.one_mem
        have hsu_pos : 0 < ρHom su := lt_of_le_of_ne hsu_nn fun h0 ↦ hu0 <|
          star_mul_self_eq_zero_iff.mp <| by
            have := congrArg Subtype.val (hρ_inj (h0.symm.trans ρHom.map_zero.symm))
            simpa [su, conjS, ratS] using this
        refine hρ_eq_of (conjS u s) (ρHom s * ρHom su) (fun q hlt ↦ ?_) (fun q hgt ↦ ?_)
        · obtain ⟨p, hp_lo, hp_hi⟩ := exists_rat_btwn ((div_lt_iff₀ hsu_pos).mpr hlt)
          have hc := os.conj u (hlt_ρ s p hp_hi)
          have hc' : (conjS u s - ratMulS p su).val ∈ P := by
            rwa [show star u * (s.val - (p : K)) * u = (conjS u s - ratMulS p su).val by
              change _ = star u * s.val * u - (p : K) * (star u * ((1 : ℚ) : K) * u)
              rw [Rat.cast_one, mul_one, mul_sub, sub_mul, ← mul_assoc (p : K),
                (Rat.commute_cast (star u) p).symm.eq, mul_assoc]] at hc
          have h0_le : 0 ≤ ρHom (conjS u s - ratMulS p su) := (hρ_cone_iff _).mp hc'
          rw [map_sub, hρ_rat] at h0_le
          exact hlt_ρ (conjS u s) q
            (by change (q : ℝ) < ρHom _; linarith [(div_lt_iff₀ hsu_pos).mp hp_lo])
        · obtain ⟨p, hp_lo, hp_hi⟩ := exists_rat_btwn ((lt_div_iff₀ hsu_pos).mpr hgt)
          have hc := os.conj u (hρ_lt s p hp_lo)
          have hc' : (ratMulS p su - conjS u s).val ∈ P := by
            rwa [show star u * ((p : K) - s.val) * u = (ratMulS p su - conjS u s).val by
              change _ = (p : K) * (star u * ((1 : ℚ) : K) * u) - star u * s.val * u
              rw [Rat.cast_one, mul_one, mul_sub, sub_mul, ← mul_assoc (p : K),
                (Rat.commute_cast (star u) p).symm.eq, mul_assoc]] at hc
          have h0_le : 0 ≤ ρHom (ratMulS p su - conjS u s) := (hρ_cone_iff _).mp hc'
          rw [map_sub, hρ_rat] at h0_le
          exact hρ_lt (conjS u s) q
            (by change ρHom _ < (q : ℝ); linarith [(lt_div_iff₀ hsu_pos).mp hp_hi])
  have hρ_sq : ∀ r : ℝ, ρHom (sqS (ιS r)) = r ^ 2 := by
    have hnonneg : ∀ r : ℝ, 0 ≤ r → ρHom (sqS (ιS r)) = r ^ 2 := fun r hr ↦ by
      have hrP : (ιS r).val ∈ P := (hρ_cone_iff (ιS r)).mpr (by rw [hρ_ιS']; exact hr)
      have hsa_r : star (ιS r).val = (ιS r).val := (ιS r).property
      have hsqP : (sqS (ιS r)).val ∈ P := by
        change (ιS r).val ^ 2 ∈ P
        simpa only [P, sq, mul_one, hsa_r] using os.conj (ιS r).val os.one_mem
      refine hρ_eq_of (sqS (ιS r)) (r ^ 2) (fun q hlt ↦ ?_) (fun q hgt ↦ ?_)
      · by_cases hq0 : q ≤ 0
        · have hc := os.add hsqP (os.rat_mem (neg_nonneg.mpr hq0))
          rwa [Rat.cast_neg, ← sub_eq_add_neg] at hc
        · push Not at hq0
          have hr_pos : 0 < r := by
            have hq_r : (0 : ℝ) < q := by exact_mod_cast hq0
            by_contra hle; have hr0 : r = 0 := le_antisymm (not_lt.mp hle) hr; subst hr0; linarith
          obtain ⟨p, hp_lo, hp_hi⟩ := exists_rat_btwn
            ((Real.sqrt_lt' hr_pos).mpr hlt : Real.sqrt (q : ℝ) < r)
          have hp_pos : 0 < p := by
            have : (0 : ℝ) < p := lt_of_le_of_lt (Real.sqrt_nonneg _) hp_lo; exact_mod_cast this
          have hsubP : (ιS r).val - (p : K) ∈ P := hlt_ρ (ιS r) p (by rwa [hρ_ιS'])
          have hsq_sub : ((ιS r).val - (p : K)) ^ 2 ∈ P := by
            have hsa : star ((ιS r).val - (p : K)) = (ιS r).val - (p : K) := by
              rw [star_sub, hsa_r, star_ratCast]
            simpa only [P, sq, mul_one, hsa] using os.conj ((ιS r).val - (p : K)) os.one_mem
          have hp2_gt : q < p ^ 2 := by
            have h1 := mul_self_lt_mul_self (Real.sqrt_nonneg _) hp_lo
            rw [Real.mul_self_sqrt (by positivity), ← sq] at h1; exact_mod_cast h1
          have hcomb := os.add (os.add hsq_sub (os.rat_mul (by positivity : 0 ≤ 2 * p) hsubP))
            (os.rat_mem (sub_nonneg.mpr hp2_gt.le))
          have hid : ((ιS r).val - (p : K)) ^ 2 + ((2 * p : ℚ) : K) * ((ιS r).val - (p : K)) +
              ((p ^ 2 - q : ℚ) : K) = (sqS (ιS r)).val - (q : K) := by
            change _ = (ιS r).val ^ 2 - (q : K)
            have h2p : ((2 * p : ℚ) : K) = (p : K) + (p : K) := by norm_cast; ring
            have hp2 : (p : K) * (p : K) = ((p ^ 2 : ℚ) : K) := by rw [← Rat.cast_mul, ← sq]
            rw [Rat.cast_sub, h2p, sq ((ιS r).val - (p : K)), sq (ιS r).val,
              sub_mul ((ιS r).val) (p : K) ((ιS r).val - (p : K)),
              add_mul (p : K) (p : K) ((ιS r).val - (p : K)),
              mul_sub ((ιS r).val), mul_sub (p : K), (Rat.commute_cast (ιS r).val p).eq, hp2]
            abel
          rwa [hid] at hcomb
      · have hq_nn : (0 : ℝ) ≤ q := (sq_nonneg r).trans hgt.le
        obtain ⟨p, hp_lo, hp_hi⟩ := exists_rat_btwn ((Real.lt_sqrt hr).mpr hgt)
        have hp_pos : 0 < p := by
          have : (0 : ℝ) < p := lt_of_le_of_lt hr hp_lo; exact_mod_cast this
        have hsq_p := cone_rat_sq_sub_sq os hp_pos (ιS r).property
          (hρ_lt (ιS r) p (by rwa [hρ_ιS']))
          (os.add (os.rat_mem hp_pos.le) hrP)
        have hp2_lt : p ^ 2 < q := by
          have h1 := mul_self_lt_mul_self (by positivity) hp_hi
          rw [Real.mul_self_sqrt hq_nn, ← sq] at h1; exact_mod_cast h1
        have hcomb := os.add (os.rat_mem (sub_nonneg.mpr hp2_lt.le)) hsq_p
        have hid : ((q - p ^ 2 : ℚ) : K) + (((p ^ 2 : ℚ) : K) - (ιS r).val ^ 2) =
            (q : K) - (sqS (ιS r)).val := by
          change _ = (q : K) - (ιS r).val ^ 2; rw [Rat.cast_sub]; abel
        rwa [hid] at hcomb
    intro r; rcases le_total 0 r with hr | hr; · exact hnonneg r hr
    · have hneg := hnonneg (-r) (by linarith)
      have heq_s : sqS (ιS (-r)) = sqS (ιS r) := Subtype.ext <| by
        change (ιS (-r)).val ^ 2 = (ιS r).val ^ 2; rw [map_neg, AddSubgroup.coe_neg, neg_sq]
      rwa [heq_s, neg_sq] at hneg
  have hι_sq : ∀ r : ℝ, (ιS r).val ^ 2 = (ιS (r ^ 2)).val := fun r ↦
    congrArg Subtype.val (hρ_inj ((hρ_sq r).trans (hρ_ιS (r ^ 2)).symm))
  have hι_jordan : ∀ r₁ r₂ : ℝ,
      (ιS r₁).val * (ιS r₂).val + (ιS r₂).val * (ιS r₁).val = (ιS (2 * r₁ * r₂)).val :=
    fun r₁ r₂ ↦ by
    have h12 := hι_sq (r₁ + r₂)
    have hsum_val : (ιS (r₁ + r₂)).val = (ιS r₁).val + (ιS r₂).val := by rw [map_add]; rfl
    have hrhs : (ιS ((r₁ + r₂) ^ 2)).val =
        (ιS (r₁ ^ 2)).val + (ιS (r₂ ^ 2)).val + (ιS (2 * r₁ * r₂)).val := by
      rw [show (r₁ + r₂) ^ 2 = r₁ ^ 2 + r₂ ^ 2 + 2 * r₁ * r₂ by ring, map_add, map_add]; rfl
    rw [hsum_val, hrhs, sq, add_mul, mul_add, mul_add, ← sq, ← sq, hι_sq r₁, hι_sq r₂] at h12
    calc (ιS r₁).val * (ιS r₂).val + (ιS r₂).val * (ιS r₁).val
        = ((ιS (r₁ ^ 2)).val + (ιS r₁).val * (ιS r₂).val +
            ((ιS r₂).val * (ιS r₁).val + (ιS (r₂ ^ 2)).val)) -
            ((ιS (r₁ ^ 2)).val + (ιS (r₂ ^ 2)).val) := by abel
      _ = (ιS (2 * r₁ * r₂)).val := by rw [h12, add_sub_cancel_left]
  have hι_sandwich : ∀ r₁ r₂ : ℝ,
      (ιS r₂).val * (ιS r₁).val * (ιS r₂).val = (ιS (r₁ * r₂ ^ 2)).val := fun r₁ r₂ ↦ by
    have hc := hρ_conj (ιS r₁) (ιS r₂).val
    have hsu_eq : conjS (ιS r₂).val (ratS 1) = sqS (ιS r₂) := Subtype.ext <| by
      change star (ιS r₂).val * ((1 : ℚ) : K) * (ιS r₂).val = (ιS r₂).val ^ 2
      rw [Rat.cast_one, mul_one, (ιS r₂).property, sq]
    rw [hρ_ιS r₁, hsu_eq, hρ_sq r₂] at hc
    have hval := congrArg Subtype.val (hρ_inj (hc.trans (hρ_ιS (r₁ * r₂ ^ 2)).symm))
    change star (ιS r₂).val * (ιS r₁).val * (ιS r₂).val = (ιS (r₁ * r₂ ^ 2)).val at hval
    rwa [(ιS r₂).property] at hval
  have hι_mul : ∀ r₁ r₂ : ℝ, (ιS (r₁ * r₂)).val = (ιS r₁).val * (ιS r₂).val := fun r₁ r₂ ↦ by
    let a := (ιS r₁).val; let b := (ιS r₂).val
    have hab_eq : a * b = b * a := sub_eq_zero.mp <| mul_self_eq_zero.mp <| by
      have habab : a * (b * a * b) + (b * a * b) * a = (ιS (2 * r₁ * (r₁ * r₂ ^ 2))).val := by
        dsimp only [a, b]; rw [hι_sandwich r₁ r₂, hι_jordan r₁ (r₁ * r₂ ^ 2)]
      have hab2a : a * (b * b) * a = (ιS (r₂ ^ 2 * r₁ ^ 2)).val := by
        dsimp only [a, b]; rw [← sq, hι_sq r₂, hι_sandwich (r₂ ^ 2) r₁]
      have hba2b : b * (a * a) * b = (ιS (r₁ ^ 2 * r₂ ^ 2)).val := by
        dsimp only [a, b]; rw [← sq, hι_sq r₁, hι_sandwich (r₁ ^ 2) r₂]
      rw [show (a * b - b * a) * (a * b - b * a) =
          (a * (b * a * b) + (b * a * b) * a) - a * (b * b) * a - b * (a * a) * b by
        simp only [sub_mul, mul_sub, mul_assoc]; abel, habab, hab2a, hba2b,
        show 2 * r₁ * (r₁ * r₂ ^ 2) = r₁ ^ 2 * r₂ ^ 2 + r₂ ^ 2 * r₁ ^ 2 by ring, map_add]
      change ((ιS (r₁ ^ 2 * r₂ ^ 2)).val + (ιS (r₂ ^ 2 * r₁ ^ 2)).val) - _ - _ = 0; abel
    have hj := hι_jordan r₁ r₂; dsimp only [a, b] at hab_eq
    rw [← hab_eq, ← two_mul, show 2 * r₁ * r₂ = r₁ * r₂ + r₁ * r₂ by ring, map_add] at hj
    change (2 : K) * ((ιS r₁).val * (ιS r₂).val) = (ιS (r₁ * r₂)).val + (ιS (r₁ * r₂)).val at hj
    rw [← two_mul ((ιS (r₁ * r₂)).val)] at hj; exact (mul_left_cancel₀ two_ne_zero hj).symm
  let ι : ℝ →+* K := {
    toFun := fun r ↦ (ιS r).val
    map_one' := by
      have h1 : ρHom (ratS 1) = (1 : ℝ) := by simpa using hρ_rat_one 1
      have hval := congrArg Subtype.val (hρ_inj ((hρ_ιS 1).trans h1.symm))
      exact hval.trans Rat.cast_one
    map_mul' := hι_mul
    map_zero' := congrArg Subtype.val ιS.map_zero
    map_add' := fun r₁ r₂ ↦ congrArg Subtype.val (ιS.map_add r₁ r₂)
  }
  have hι_sa : ∀ s : K, star s = s ↔ ∃ r : ℝ, ι r = s := fun s ↦
    ⟨fun hs ↦ ⟨ρHom ⟨s, hs⟩, congrArg Subtype.val (hιS_ρ ⟨s, hs⟩)⟩,
      fun ⟨r, hr⟩ ↦ hr ▸ (ιS r).property⟩
  have hι_cent : ∀ (r : ℝ) (a : K), ι r * a = a * ι r := fun r a ↦ by
    by_cases ha0 : a = 0; · rw [ha0, mul_zero, zero_mul]
    · have hu0 : star a ≠ 0 := star_ne_zero.mpr ha0
      have hc := hρ_conj (ιS r) (star a); rw [hρ_ιS r] at hc
      have hval := congrArg Subtype.val
        (hρ_inj (hc.trans (hρ_ιS (r * ρHom (conjS (star a) (ratS 1)))).symm))
      change star (star a) * ι r * star a = ι (r * ρHom (conjS (star a) (ratS 1))) at hval
      rw [map_mul, show ι (ρHom (conjS (star a) (ratS 1))) = (conjS (star a) (ratS 1)).val from
        congrArg Subtype.val (hιS_ρ _)] at hval
      dsimp only [conjS, ratS] at hval; rw [Rat.cast_one, mul_one, star_star] at hval
      have hmul := congrArg (· * (star a)⁻¹) hval
      rw [mul_assoc (a * ι r), mul_inv_cancel₀ hu0, mul_one,
        mul_assoc (ι r), mul_assoc a, mul_inv_cancel₀ hu0, mul_one] at hmul
      exact hmul.symm
  have hι_pos : ∀ r : ℝ, 0 ≤ r ↔ ι r ∈ P := fun r ↦ by
    change 0 ≤ r ↔ (ιS r).val ∈ P; rw [hρ_cone_iff (ιS r), hρ_ιS']
  have htwo_pos : ∀ a b : K, star a * a + star b * b = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have haP : star a * a ∈ P := by simpa only [mul_one] using os.conj a os.one_mem
    have hbP : star b * b ∈ P := by simpa only [mul_one] using os.conj b os.one_mem
    have ha0 : star a * a = 0 :=
      (os.pointed (star a * a)).mp ⟨haP, eq_neg_of_add_eq_zero_right hab ▸ hbP⟩
    exact ⟨star_mul_self_eq_zero_iff.mp ha0,
      star_mul_self_eq_zero_iff.mp (by rwa [ha0, zero_add] at hab)⟩
  refine ⟨ι, ⟨hι_sa, hι_cent, hι_pos, htwo_pos⟩, ?_⟩
  intro ι' ⟨hι'_sa, _, _, _⟩
  have hex : ∀ r : ℝ, ∃ x : ℝ, ι x = ι' r := fun r ↦
    (hι_sa (ι' r)).mp ((hι'_sa (ι' r)).mpr ⟨r, rfl⟩)
  choose g hg using hex
  let gHom : ℝ →+* ℝ := {
    toFun := g
    map_one' := ι.injective (by rw [hg 1, map_one, map_one])
    map_mul' := fun x y ↦ ι.injective (by rw [hg (x * y), map_mul, map_mul, hg x, hg y])
    map_zero' := ι.injective (by rw [hg 0, map_zero, map_zero])
    map_add' := fun x y ↦ ι.injective (by rw [hg (x + y), map_add, map_add, hg x, hg y])
  }
  ext r
  have hgr : g r = r := DFunLike.congr_fun (real_ringHom_eq_id gHom) r
  rw [← hg r, hgr]

end PaperLib.OrthomodularSpace

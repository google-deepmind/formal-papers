module

public import PaperLib.NumberTheory.MultipleZeta.SeqHarmonicSum
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Multiple $q$-Harmonic Sums at Roots of Unity

This module develops finite multiple $q$-harmonic sums $H_n(\mathbf{s}; \mathbf{t}; q)$ and
multiple $q$-harmonic star sums $H_n^\star(\mathbf{s}; \mathbf{t}; q)$ over an arbitrary field $K$,
their cyclotomic specializations $z_n(\mathbf{s}; \zeta)$ and $z_n^\star(\mathbf{s}; \zeta)$ at
roots of unity, cyclotomic $q$-integer identities, and the exact closed binomial evaluation for
homogeneous all-ones tuples $\{1\}^r$:
* algebraic definitions via `MultipleZeta.seqHarmonicSum`, `MultipleZeta.seqHarmonicStarSum`, and
  `QAnalogue.qInt`, together with boundary, singleton, right-append, monotone-tuple, and field
  homomorphism APIs;
* cyclotomic $q$-integer identities for primitive $n$-th roots of unity $\zeta$: nonvanishing of
  $[k]_\zeta$ for $1 \le k < n$, reflection $[n - k]_\zeta = -\zeta^{-k}[k]_\zeta$, and the root
  products $\prod_{k=1}^{n-1} (1 - \zeta^k) = n$ and
  $(1 - \zeta)^{n-1} \prod_{k=1}^{n-1} [k]_\zeta = n$;
* generating-polynomial coefficient identity relating $z_n(\{c\}^r; \zeta)$ to coefficients of
  $\prod_{k=1}^{n-1} ((1 - \zeta^k)^c + \zeta^{k(c-1)} X)$ and the exact formula for
  $z_n(\{1\}^r; \zeta)$;
* concrete evaluation witnesses at $n = 1$ and $n = 3$ over $\mathbb{C}$.

## Main declarations

- `MultipleZeta.qHarmonicSum`, `MultipleZeta.qHarmonicStarSum`: multiple $q$-harmonic and
  $q$-harmonic star sums $H_n(\mathbf{s}; \mathbf{t}; q)$ and
  $H_n^\star(\mathbf{s}; \mathbf{t}; q)$ over a field $K$
- `MultipleZeta.cyclotomicQHarmonic`, `MultipleZeta.cyclotomicQHarmonicStar`: cyclotomic
  specializations $z_n(\mathbf{s}; \zeta)$ and $z_n^\star(\mathbf{s}; \zeta)$
- `MultipleZeta.qInt_ne_zero_of_isPrimitiveRoot`, `MultipleZeta.qInt_sub_of_pow_eq_one`,
  `MultipleZeta.prod_Icc_one_sub_pow_of_isPrimitiveRoot`,
  `MultipleZeta.prod_Icc_qInt_of_isPrimitiveRoot`: cyclotomic $q$-integer identities
- `MultipleZeta.cyclotomicQHarmonic_replicate_eq_coeff`: generating-polynomial coefficient bridge
- `MultipleZeta.cyclotomicQHarmonic_replicate_one`: closed form for $z_n(\{1\}^r; \zeta)$
- `MultipleZeta.cyclotomicQHarmonic_one_witness`,
  `MultipleZeta.cyclotomicQHarmonic_three_replicate_one_witness`: concrete witnesses over
  $\mathbb{C}$

## References

* Khodabakhsh Hessami Pilehrood, Tatiana Hessami Pilehrood, Roberto Tauraso, *On $3-2-1$ values
  of finite multiple harmonic $q$-series at roots of unity*, arXiv:2101.03576 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace MultipleZeta

open Finset

section DefinitionsAndAPI

variable {K L : Type*} [Field K] [Field L]

/-- Multiple $q$-harmonic sum
$H_n(\mathbf{s}; \mathbf{t}; q) = \sum_{1 \le k_1 < \cdots < k_r \le n}
  \prod_{i=1}^r q^{k_i t_i} / [k_i]_q^{s_i}$
associated to exponent list `s`, shift list `t`, upper bound `n`, and parameter `q` in a field `K`.
-/
def qHarmonicSum (q : K) (n : ℕ) (s : List ℕ) (t : List ℤ) : K :=
  seqHarmonicSum n
    (List.zipWith (fun si ti (m : ℕ) ↦
      q ^ ((m : ℤ) * ti) / QAnalogue.qInt q m ^ si) s t).reverse

/-- Multiple $q$-harmonic star sum
$H_n^\star(\mathbf{s}; \mathbf{t}; q) = \sum_{1 \le k_1 \le \cdots \le k_r \le n}
  \prod_{i=1}^r q^{k_i t_i} / [k_i]_q^{s_i}$
associated to exponent list `s`, shift list `t`, upper bound `n`, and parameter `q` in a field `K`.
-/
def qHarmonicStarSum (q : K) (n : ℕ) (s : List ℕ) (t : List ℤ) : K :=
  seqHarmonicStarSum n
    (List.zipWith (fun si ti (m : ℕ) ↦
      q ^ ((m : ℤ) * ti) / QAnalogue.qInt q m ^ si) s t).reverse

/-- Cyclotomic multiple $q$-harmonic sum
$z_n(\mathbf{s}; \zeta) = H_{n-1}(\mathbf{s}; \mathbf{s} - \{1\}^r; \zeta)$
at parameter `ζ` in a field `K`. -/
def cyclotomicQHarmonic (n : ℕ) (s : List ℕ) (ζ : K) : K :=
  qHarmonicSum ζ (n - 1) s (s.map fun (si : ℕ) ↦ (si : ℤ) - 1)

/-- Cyclotomic multiple $q$-harmonic star sum
$z_n^\star(\mathbf{s}; \zeta) = H_{n-1}^\star(\mathbf{s}; \mathbf{s} - \{1\}^r; \zeta)$
at parameter `ζ` in a field `K`. -/
def cyclotomicQHarmonicStar (n : ℕ) (s : List ℕ) (ζ : K) : K :=
  qHarmonicStarSum ζ (n - 1) s (s.map fun (si : ℕ) ↦ (si : ℤ) - 1)

/-- Explicit definition of `MultipleZeta.qHarmonicSum`. -/
theorem qHarmonicSum_def (q : K) (n : ℕ) (s : List ℕ) (t : List ℤ) : qHarmonicSum q n s t =
    seqHarmonicSum n (List.zipWith (fun si ti (m : ℕ) ↦
      q ^ ((m : ℤ) * ti) / QAnalogue.qInt q m ^ si) s t).reverse := by
  unfold qHarmonicSum; rfl

/-- Explicit definition of `MultipleZeta.qHarmonicStarSum`. -/
theorem qHarmonicStarSum_def (q : K) (n : ℕ) (s : List ℕ) (t : List ℤ) :
    qHarmonicStarSum q n s t = seqHarmonicStarSum n (List.zipWith (fun si ti (m : ℕ) ↦
      q ^ ((m : ℤ) * ti) / QAnalogue.qInt q m ^ si) s t).reverse := by
  unfold qHarmonicStarSum; rfl

/-- Explicit definition of `MultipleZeta.cyclotomicQHarmonic`. -/
theorem cyclotomicQHarmonic_def (n : ℕ) (s : List ℕ) (ζ : K) : cyclotomicQHarmonic n s ζ =
    qHarmonicSum ζ (n - 1) s (s.map fun (si : ℕ) ↦ (si : ℤ) - 1) := by
  unfold cyclotomicQHarmonic; rfl

/-- Explicit definition of `MultipleZeta.cyclotomicQHarmonicStar`. -/
theorem cyclotomicQHarmonicStar_def (n : ℕ) (s : List ℕ) (ζ : K) :
    cyclotomicQHarmonicStar n s ζ =
      qHarmonicStarSum ζ (n - 1) s (s.map fun (si : ℕ) ↦ (si : ℤ) - 1) := by
  unfold cyclotomicQHarmonicStar; rfl

/-- Empty left exponent list evaluation $H_n(\varnothing; \mathbf{t}; q) = 1$. -/
@[simp, grind =] theorem qHarmonicSum_nil_left (q : K) (n : ℕ) (t : List ℤ) :
    qHarmonicSum q n [] t = 1 := by simp [qHarmonicSum_def]

/-- Empty right shift list evaluation $H_n(\mathbf{s}; \varnothing; q) = 1$. -/
@[simp, grind =] theorem qHarmonicSum_nil_right (q : K) (n : ℕ) (s : List ℕ) :
    qHarmonicSum q n s [] = 1 := by simp [qHarmonicSum_def]

/-- Empty left exponent list evaluation $H_n^\star(\varnothing; \mathbf{t}; q) = 1$. -/
@[simp, grind =] theorem qHarmonicStarSum_nil_left (q : K) (n : ℕ) (t : List ℤ) :
    qHarmonicStarSum q n [] t = 1 := by simp [qHarmonicStarSum_def]

/-- Empty right shift list evaluation $H_n^\star(\mathbf{s}; \varnothing; q) = 1$. -/
@[simp, grind =] theorem qHarmonicStarSum_nil_right (q : K) (n : ℕ) (s : List ℕ) :
    qHarmonicStarSum q n s [] = 1 := by simp [qHarmonicStarSum_def]

private lemma zipWith_reverse_ne_nil {α β γ : Type*} (f : α → β → γ)
    {s : List α} {t : List β} (hs : s ≠ []) (ht : t ≠ []) :
    (List.zipWith f s t).reverse ≠ [] := by
  cases s <;> cases t <;> simp_all

/-- At upper bound $n = 0$, $H_0(\mathbf{s}; \mathbf{t}; q) = 0$ for nonempty lists `s` and `t`. -/
@[simp, grind =] theorem qHarmonicSum_zero_of_ne_nil (q : K) {s : List ℕ} {t : List ℤ}
    (hs : s ≠ []) (ht : t ≠ []) : qHarmonicSum q 0 s t = 0 := by
  rw [qHarmonicSum_def]; exact seqHarmonicSum_zero_of_ne_nil (zipWith_reverse_ne_nil _ hs ht)

/-- At upper bound $n = 0$, $H_0^\star(\mathbf{s}; \mathbf{t}; q) = 0$ for nonempty lists `s` and
`t`. -/
@[simp, grind =] theorem qHarmonicStarSum_zero_of_ne_nil (q : K) {s : List ℕ} {t : List ℤ}
    (hs : s ≠ []) (ht : t ≠ []) : qHarmonicStarSum q 0 s t = 0 := by
  rw [qHarmonicStarSum_def]
  exact seqHarmonicStarSum_zero_of_ne_nil (zipWith_reverse_ne_nil _ hs ht)

/-- When the upper bound $n$ is strictly less than `min s.length t.length`,
`qHarmonicSum q n s t = 0`. -/
@[simp, grind =] theorem qHarmonicSum_of_lt_length (q : K) {n : ℕ} {s : List ℕ} {t : List ℤ}
    (h : n < min s.length t.length) : qHarmonicSum q n s t = 0 := by
  rw [qHarmonicSum_def]
  exact seqHarmonicSum_of_lt_length (by simpa [List.length_reverse, List.length_zipWith] using h)

/-- Depth-$1$ evaluation $H_n([s_1]; [t_1]; q) = \sum_{m=1}^n q^{m t_1} / [m]_q^{s_1}$. -/
@[simp, grind =] theorem qHarmonicSum_singleton (q : K) (n : ℕ) (s₁ : ℕ) (t₁ : ℤ) :
    qHarmonicSum q n [s₁] [t₁] =
      ∑ m ∈ Finset.Icc 1 n, q ^ ((m : ℤ) * t₁) / QAnalogue.qInt q m ^ s₁ := by
  simp [qHarmonicSum_def]

/-- Depth-$1$ star evaluation $H_n^\star([s_1]; [t_1]; q) = \sum_{m=1}^n q^{m t_1} / [m]_q^{s_1}$.
-/
@[simp, grind =] theorem qHarmonicStarSum_singleton (q : K) (n : ℕ) (s₁ : ℕ) (t₁ : ℤ) :
    qHarmonicStarSum q n [s₁] [t₁] =
      ∑ m ∈ Finset.Icc 1 n, q ^ ((m : ℤ) * t₁) / QAnalogue.qInt q m ^ s₁ := by
  simp [qHarmonicStarSum_def]

private lemma zipWith_append_singleton_eq {α β γ : Type*} (f : α → β → γ)
    {s : List α} {t : List β} (hlen : s.length = t.length) (a : α) (b : β) :
    List.zipWith f (s ++ [a]) (t ++ [b]) = List.zipWith f s t ++ [f a b] := by
  induction s generalizing t with
  | nil => cases t with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases t with | nil => simp at hlen | cons y ys =>
      simp only [List.length_cons] at hlen; simp [List.zipWith_cons_cons, ih (Nat.succ.inj hlen)]

/-- Right-append step recurrence for `qHarmonicSum` when `s.length = t.length`:
$H_n(\mathbf{s} ++ [s_1]; \mathbf{t} ++ [t_1]; q) =
  \sum_{m=1}^n \frac{q^{m t_1}}{[m]_q^{s_1}} H_{m-1}(\mathbf{s}; \mathbf{t}; q)$. -/
@[grind =] theorem qHarmonicSum_append_singleton (q : K) (n : ℕ) {s : List ℕ} {t : List ℤ}
    (hlen : s.length = t.length) (s₁ : ℕ) (t₁ : ℤ) :
    qHarmonicSum q n (s ++ [s₁]) (t ++ [t₁]) = ∑ m ∈ Finset.Icc 1 n,
      (q ^ ((m : ℤ) * t₁) / QAnalogue.qInt q m ^ s₁) * qHarmonicSum q (m - 1) s t := by
  rw [qHarmonicSum_def, zipWith_append_singleton_eq _ hlen, List.reverse_append,
    List.reverse_singleton, List.singleton_append, seqHarmonicSum_cons]; rfl

/-- Right-append step recurrence for `qHarmonicStarSum` when `s.length = t.length`:
$H_n^\star(\mathbf{s} ++ [s_1]; \mathbf{t} ++ [t_1]; q) =
  \sum_{m=1}^n \frac{q^{m t_1}}{[m]_q^{s_1}} H_m^\star(\mathbf{s}; \mathbf{t}; q)$. -/
@[grind =] theorem qHarmonicStarSum_append_singleton (q : K) (n : ℕ) {s : List ℕ} {t : List ℤ}
    (hlen : s.length = t.length) (s₁ : ℕ) (t₁ : ℤ) :
    qHarmonicStarSum q n (s ++ [s₁]) (t ++ [t₁]) = ∑ m ∈ Finset.Icc 1 n,
      (q ^ ((m : ℤ) * t₁) / QAnalogue.qInt q m ^ s₁) * qHarmonicStarSum q m s t := by
  rw [qHarmonicStarSum_def, zipWith_append_singleton_eq _ hlen, List.reverse_append,
    List.reverse_singleton, List.singleton_append, seqHarmonicStarSum_cons]; rfl

/-- Equivalence of `qHarmonicSum` (when `s.length = t.length`) with the sum over strictly
increasing tuples `k : Fin s.length → Fin n` via $k_i = k(i) + 1$. -/
theorem qHarmonicSum_eq_sum_strictMono (q : K) (n : ℕ) {s : List ℕ} {t : List ℤ}
    (hlen : s.length = t.length) :
    qHarmonicSum q n s t =
      ∑ k : {k : Fin s.length → Fin n // StrictMono k},
        ∏ i : Fin s.length,
          q ^ ((((k.val i : ℕ) + 1 : ℕ) : ℤ) * t[i]) /
            QAnalogue.qInt q ((k.val i : ℕ) + 1) ^ s[i] := by
  let L := List.zipWith (fun si ti (m : ℕ) ↦ q ^ ((m : ℤ) * ti) / QAnalogue.qInt q m ^ si) s t
  have hL : L.length = s.length := by simp [L, hlen]
  have hrev : L.reverse.length = s.length := by simp [hL]
  rw [qHarmonicSum_def, seqHarmonicSum_eq_sum_strictAnti]
  let e : {k : Fin s.length → Fin n // StrictMono k} ≃
      {m : Fin L.reverse.length → Fin n // StrictAnti m} :=
    { toFun := fun k ↦ ⟨fun j ↦ k.val (j.cast hrev).rev, fun _ _ h ↦
        k.property (Fin.rev_lt_rev.mpr ((Fin.cast_lt_cast hrev).mpr h))⟩
      invFun := fun m ↦ ⟨fun i ↦ m.val (i.rev.cast hrev.symm), fun _ _ h ↦
        m.property ((Fin.cast_lt_cast hrev.symm).mpr (Fin.rev_lt_rev.mpr h))⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp) }
  refine Fintype.sum_equiv e.symm _ _ fun m ↦ ?_
  let eIdx : Fin L.reverse.length ≃ Fin s.length :=
    ⟨fun j ↦ (j.cast hrev).rev, fun i ↦ i.rev.cast hrev.symm, fun _ ↦ by simp, fun _ ↦ by simp⟩
  refine Fintype.prod_equiv eIdx _ _ fun j ↦ ?_
  have hget : L.reverse[(j : ℕ)] = L[(eIdx j : ℕ)]'(by rw [hL]; exact (eIdx j).isLt) := by
    rw [List.getElem_reverse]; congr 1; simp [eIdx]; omega
  change L.reverse[(j : ℕ)] _ = _; rw [hget]; simp [L, e, eIdx]

/-- Equivalence of `qHarmonicStarSum` (when `s.length = t.length`) with the sum over weakly
increasing tuples `k : Fin s.length → Fin n` via $k_i = k(i) + 1$. -/
theorem qHarmonicStarSum_eq_sum_monotone (q : K) (n : ℕ) {s : List ℕ} {t : List ℤ}
    (hlen : s.length = t.length) :
    qHarmonicStarSum q n s t =
      ∑ k : {k : Fin s.length → Fin n // Monotone k},
        ∏ i : Fin s.length,
          q ^ ((((k.val i : ℕ) + 1 : ℕ) : ℤ) * t[i]) /
            QAnalogue.qInt q ((k.val i : ℕ) + 1) ^ s[i] := by
  let L := List.zipWith (fun si ti (m : ℕ) ↦ q ^ ((m : ℤ) * ti) / QAnalogue.qInt q m ^ si) s t
  have hL : L.length = s.length := by simp [L, hlen]
  have hrev : L.reverse.length = s.length := by simp [hL]
  rw [qHarmonicStarSum_def, seqHarmonicStarSum_eq_sum_antitone]
  let e : {k : Fin s.length → Fin n // Monotone k} ≃
      {m : Fin L.reverse.length → Fin n // Antitone m} :=
    { toFun := fun k ↦ ⟨fun j ↦ k.val (j.cast hrev).rev, fun _ _ h ↦
        k.property (Fin.rev_le_rev.mpr ((Fin.cast_le_cast hrev).mpr h))⟩
      invFun := fun m ↦ ⟨fun i ↦ m.val (i.rev.cast hrev.symm), fun _ _ h ↦
        m.property ((Fin.cast_le_cast hrev.symm).mpr (Fin.rev_le_rev.mpr h))⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp) }
  refine Fintype.sum_equiv e.symm _ _ fun m ↦ ?_
  let eIdx : Fin L.reverse.length ≃ Fin s.length :=
    ⟨fun j ↦ (j.cast hrev).rev, fun i ↦ i.rev.cast hrev.symm, fun _ ↦ by simp, fun _ ↦ by simp⟩
  refine Fintype.prod_equiv eIdx _ _ fun j ↦ ?_
  have hget : L.reverse[(j : ℕ)] = L[(eIdx j : ℕ)]'(by rw [hL]; exact (eIdx j).isLt) := by
    rw [List.getElem_reverse]; congr 1; simp [eIdx]; omega
  change L.reverse[(j : ℕ)] _ = _; rw [hget]; simp [L, e, eIdx]

private lemma map_zipWith_qHarmonicTerm (φ : K →+* L) (q : K) (s : List ℕ) (t : List ℤ) :
    (List.zipWith (fun si ti (m : ℕ) ↦
        q ^ ((m : ℤ) * ti) / QAnalogue.qInt q m ^ si) s t).reverse.map
      (fun f m ↦ φ (f m)) =
      (List.zipWith (fun si ti (m : ℕ) ↦
        (φ q) ^ ((m : ℤ) * ti) / QAnalogue.qInt (φ q) m ^ si) s t).reverse := by
  rw [List.map_reverse]; congr 1
  induction s generalizing t with
  | nil => simp
  | cons a s' ih =>
    cases t with | nil => simp | cons b t' =>
      simp only [List.zipWith_cons_cons, List.map_cons, ih]
      congr 1; funext m; rw [map_div₀, map_zpow₀, map_pow, QAnalogue.map_qInt]

/-- Field homomorphisms commute with `MultipleZeta.qHarmonicSum`. -/
theorem map_qHarmonicSum (φ : K →+* L) (q : K) (n : ℕ) (s : List ℕ) (t : List ℤ) :
    φ (qHarmonicSum q n s t) = qHarmonicSum (φ q) n s t := by
  rw [qHarmonicSum_def, seqHarmonicSum_map_ringHom, map_zipWith_qHarmonicTerm, ← qHarmonicSum_def]

/-- Field homomorphisms commute with `MultipleZeta.qHarmonicStarSum`. -/
theorem map_qHarmonicStarSum (φ : K →+* L) (q : K) (n : ℕ) (s : List ℕ) (t : List ℤ) :
    φ (qHarmonicStarSum q n s t) = qHarmonicStarSum (φ q) n s t := by
  rw [qHarmonicStarSum_def, seqHarmonicStarSum_map_ringHom, map_zipWith_qHarmonicTerm,
    ← qHarmonicStarSum_def]

/-- Empty-tuple cyclotomic evaluation $z_n(\varnothing; \zeta) = 1$. -/
@[simp, grind =] theorem cyclotomicQHarmonic_nil (n : ℕ) (ζ : K) :
    cyclotomicQHarmonic n [] ζ = 1 := by simp [cyclotomicQHarmonic_def]

/-- Empty-tuple cyclotomic star evaluation $z_n^\star(\varnothing; \zeta) = 1$. -/
@[simp, grind =] theorem cyclotomicQHarmonicStar_nil (n : ℕ) (ζ : K) :
    cyclotomicQHarmonicStar n [] ζ = 1 := by simp [cyclotomicQHarmonicStar_def]

/-- At $n = 1$, $z_1(\mathbf{s}; \zeta) = 0$ for every nonempty exponent list `s`. -/
@[simp, grind =] theorem cyclotomicQHarmonic_one_of_ne_nil {s : List ℕ} (hs : s ≠ []) (ζ : K) :
    cyclotomicQHarmonic 1 s ζ = 0 := qHarmonicSum_zero_of_ne_nil ζ hs (mt List.map_eq_nil_iff.mp hs)

/-- At $n = 1$, $z_1^\star(\mathbf{s}; \zeta) = 0$ for every nonempty exponent list `s`. -/
@[simp, grind =] theorem cyclotomicQHarmonicStar_one_of_ne_nil {s : List ℕ} (hs : s ≠ [])
    (ζ : K) : cyclotomicQHarmonicStar 1 s ζ = 0 :=
  qHarmonicStarSum_zero_of_ne_nil ζ hs (mt List.map_eq_nil_iff.mp hs)

/-- At $n = 0$, $z_0(\mathbf{s}; \zeta) = 0$ for every nonempty exponent list `s`. -/
@[simp, grind =] theorem cyclotomicQHarmonic_zero_of_ne_nil {s : List ℕ} (hs : s ≠ []) (ζ : K) :
    cyclotomicQHarmonic 0 s ζ = 0 := qHarmonicSum_zero_of_ne_nil ζ hs (mt List.map_eq_nil_iff.mp hs)

/-- At $n = 0$, $z_0^\star(\mathbf{s}; \zeta) = 0$ for every nonempty exponent list `s`. -/
@[simp, grind =] theorem cyclotomicQHarmonicStar_zero_of_ne_nil {s : List ℕ} (hs : s ≠ [])
    (ζ : K) : cyclotomicQHarmonicStar 0 s ζ = 0 :=
  qHarmonicStarSum_zero_of_ne_nil ζ hs (mt List.map_eq_nil_iff.mp hs)

/-- Equivalence of `cyclotomicQHarmonic` with the sum over strictly increasing tuples
`k : Fin s.length → Fin (n - 1)` via $k_i = k(i) + 1$. -/
theorem cyclotomicQHarmonic_eq_sum_strictMono (n : ℕ) (s : List ℕ) (ζ : K) :
    cyclotomicQHarmonic n s ζ = ∑ k : {k : Fin s.length → Fin (n - 1) // StrictMono k},
      ∏ i : Fin s.length, ζ ^ ((((k.val i : ℕ) + 1 : ℕ) : ℤ) * ((s[i] : ℤ) - 1)) /
        QAnalogue.qInt ζ ((k.val i : ℕ) + 1) ^ s[i] := by
  rw [cyclotomicQHarmonic_def, qHarmonicSum_eq_sum_strictMono ζ (n - 1) (List.length_map _).symm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_; simp

/-- Equivalence of `cyclotomicQHarmonicStar` with the sum over weakly increasing tuples
`k : Fin s.length → Fin (n - 1)` via $k_i = k(i) + 1$. -/
theorem cyclotomicQHarmonicStar_eq_sum_monotone (n : ℕ) (s : List ℕ) (ζ : K) :
    cyclotomicQHarmonicStar n s ζ = ∑ k : {k : Fin s.length → Fin (n - 1) // Monotone k},
      ∏ i : Fin s.length, ζ ^ ((((k.val i : ℕ) + 1 : ℕ) : ℤ) * ((s[i] : ℤ) - 1)) /
        QAnalogue.qInt ζ ((k.val i : ℕ) + 1) ^ s[i] := by
  rw [cyclotomicQHarmonicStar_def,
    qHarmonicStarSum_eq_sum_monotone ζ (n - 1) (List.length_map _).symm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_; simp

end DefinitionsAndAPI

section CyclotomicQInt

variable {K : Type*} [Field K]

/-- For a primitive $n$-th root of unity $\zeta \in K$ and any $1 \le k < n$,
the $q$-integer $[k]_\zeta$ is nonzero in $K$. -/
theorem qInt_ne_zero_of_isPrimitiveRoot {n k : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hk1 : 1 ≤ k) (hkn : k < n) : QAnalogue.qInt ζ k ≠ 0 := by
  have hmul : (1 - ζ) * QAnalogue.qInt ζ k = 1 - ζ ^ k := QAnalogue.one_sub_mul_qInt ζ k
  have hpow : ζ ^ k ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) hkn
  intro h0; rw [h0, mul_zero] at hmul; exact hpow (sub_eq_zero.mp hmul.symm).symm

/-- Reflection identity $[n - k]_\zeta = -\zeta^{-k} [k]_\zeta$ in a field $K$ when
$\zeta^n = 1$, $\zeta \ne 1$, and $k \le n$. -/
theorem qInt_sub_of_pow_eq_one {n k : ℕ} {ζ : K} (hζ : ζ ^ n = 1) (hζ1 : ζ ≠ 1) (hk : k ≤ n) :
    QAnalogue.qInt ζ (n - k) = -(ζ ^ (-(k : ℤ))) * QAnalogue.qInt ζ k := by
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  · have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hn0] at hζ; exact zero_ne_one hζ
    apply mul_left_cancel₀ (sub_ne_zero.mpr hζ1.symm)
    rw [QAnalogue.one_sub_mul_qInt, mul_left_comm, QAnalogue.one_sub_mul_qInt]
    have hz : ζ ^ (-(k : ℤ)) * ζ ^ k = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hζ0, neg_add_cancel, zpow_zero]
    have hnk : ζ ^ (-(k : ℤ)) = ζ ^ (n - k) := by
      apply mul_right_cancel₀ (pow_ne_zero k hζ0); rw [hz, ← pow_add, Nat.sub_add_cancel hk, hζ]
    rw [← hnk, neg_mul, mul_sub, mul_one, hz]; ring

/-- Product identity $\prod_{k=1}^{n-1} (1 - \zeta^k) = n$ for a primitive $n$-th root of unity
$\zeta$ ($n > 0$) in a field $K$. -/
theorem prod_Icc_one_sub_pow_of_isPrimitiveRoot {n : ℕ} (hn : 0 < n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) : ∏ k ∈ Finset.Icc 1 (n - 1), (1 - ζ ^ k) = (n : K) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; rw [Nat.succ_sub_one]
  have hbij : ∏ k ∈ Finset.Icc 1 m, (1 - ζ ^ k) = ∏ k ∈ Finset.range m, (1 - ζ ^ (k + 1)) := by
    refine Finset.prod_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by
        rw [Finset.mem_range] at hj; omega⟩, by omega⟩) (fun k hk ↦ ?_)
    · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · rw [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel hk.1]
  rw [hbij, hζ.prod_one_sub_pow_eq_order, Nat.cast_succ]

/-- Product identity $(1 - \zeta)^{n - 1} \prod_{k=1}^{n-1} [k]_\zeta = n$ for a primitive $n$-th
root of unity $\zeta$ ($n > 0$) in a field $K$. -/
theorem prod_Icc_qInt_of_isPrimitiveRoot {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (1 - ζ) ^ (n - 1) * ∏ k ∈ Finset.Icc 1 (n - 1), QAnalogue.qInt ζ k = (n : K) := by
  have hcard : (Finset.Icc 1 (n - 1)).card = n - 1 := by simp
  conv_lhs => arg 1; rw [← hcard, ← Finset.prod_const]
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun k _ ↦ QAnalogue.one_sub_mul_qInt ζ k,
    prod_Icc_one_sub_pow_of_isPrimitiveRoot hn hζ]

end CyclotomicQInt

section HomogeneousAllOnes

open scoped Polynomial

private lemma coeff_prod_one_add_C_mul_X {K : Type*} [Field K] (f : ℕ → K) (m r : ℕ) :
    (∏ k ∈ Finset.Icc 1 m, (1 + Polynomial.C (f k) * Polynomial.X)).coeff r =
      seqHarmonicSum m (List.replicate r f) := by
  induction m generalizing r with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.prod_empty]
    cases r with
    | zero => simp
    | succ r =>
      rw [Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero r),
        seqHarmonicSum_zero_of_ne_nil (by simp)]
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos m)]
    cases r with
    | zero =>
      rw [mul_add, mul_one, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X_zero,
        add_zero, ih 0]; simp
    | succ r =>
      rw [mul_add, mul_one, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C, ih (r + 1), ih r, List.replicate_succ, seqHarmonicSum_succ,
        mul_comm (f (m + 1))]

private lemma coeff_comp_C_mul_X {K : Type*} [CommRing K] (P : K[X]) (a : K) (r : ℕ) :
    (P.comp (Polynomial.C a * Polynomial.X)).coeff r = P.coeff r * a ^ r := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, add_mul]
  | monomial n b =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      mul_comm (Polynomial.C b), ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
    split_ifs with h <;> simp [h, mul_comm]

/-- Generating-polynomial coefficient formula for homogeneous cyclotomic multiple $q$-harmonic
sums: for any primitive $n$-th root of unity $\zeta$ ($n > 0$) and $c \ge 1$,
$n^c \, z_n(\{c\}^r; \zeta) = [X^r]\!\left(\prod_{k=1}^{n-1}
  \bigl((1 - \zeta^k)^c + \zeta^{k(c-1)} X\bigr)\right) (1 - \zeta)^{cr}$. -/
theorem cyclotomicQHarmonic_replicate_eq_coeff {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (c r : ℕ) (hc : 1 ≤ c) :
    (n : K) ^ c * cyclotomicQHarmonic n (List.replicate r c) ζ =
      (∏ k ∈ Finset.Icc 1 (n - 1),
        (Polynomial.C ((1 - ζ ^ k) ^ c) +
          Polynomial.C (ζ ^ (k * (c - 1))) * Polynomial.X)).coeff r * (1 - ζ) ^ (c * r) := by
  let P : K[X] := ∏ k ∈ Finset.Icc 1 (n - 1),
    (Polynomial.C ((1 - ζ ^ k) ^ c) + Polynomial.C (ζ ^ (k * (c - 1))) * Polynomial.X)
  change (n : K) ^ c * cyclotomicQHarmonic n (List.replicate r c) ζ = P.coeff r * (1 - ζ) ^ (c * r)
  rcases (Nat.succ_le_of_lt hn).eq_or_lt with hn1_eq | hn1
  · subst hn1_eq; have hζ1 : ζ = 1 := IsPrimitiveRoot.one_right_iff.mp hζ
    cases r with
    | zero => simp [P]
    | succ r => simp [P, hζ1, Nat.mul_ne_zero (by omega : c ≠ 0) (Nat.succ_ne_zero r)]
  · have hcomp : P.comp (Polynomial.C ((1 - ζ) ^ c) * Polynomial.X) =
        Polynomial.C ((n : K) ^ c) * ∏ k ∈ Finset.Icc 1 (n - 1),
          (1 + Polynomial.C (ζ ^ ((k : ℤ) * ((c : ℤ) - 1)) /
            QAnalogue.qInt ζ k ^ c) * Polynomial.X) := by
      dsimp only [P]; rw [Polynomial.prod_comp]
      have hfactor : ∀ k ∈ Finset.Icc 1 (n - 1),
          (Polynomial.C ((1 - ζ ^ k) ^ c) +
            Polynomial.C (ζ ^ (k * (c - 1))) * Polynomial.X).comp
              (Polynomial.C ((1 - ζ) ^ c) * Polynomial.X) =
            Polynomial.C ((1 - ζ ^ k) ^ c) *
              (1 + Polynomial.C (ζ ^ ((k : ℤ) * ((c : ℤ) - 1)) /
                QAnalogue.qInt ζ k ^ c) * Polynomial.X) := by
        intro k hk; rw [Finset.mem_Icc] at hk
        have hqk : QAnalogue.qInt ζ k ≠ 0 := qInt_ne_zero_of_isPrimitiveRoot hζ hk.1 (by omega)
        have hzk : (1 - ζ ^ k) ^ c = (1 - ζ) ^ c * QAnalogue.qInt ζ k ^ c := by
          rw [← QAnalogue.one_sub_mul_qInt ζ k, mul_pow]
        have hzpow : ζ ^ ((k : ℤ) * ((c : ℤ) - 1)) = ζ ^ (k * (c - 1)) := by
          rw [← zpow_natCast, Nat.cast_mul, Nat.cast_sub hc, Nat.cast_one]
        simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp,
          Polynomial.X_comp, mul_add, mul_one, ← mul_assoc, ← map_mul, hzpow]
        congr 2; rw [hzk]; field_simp [pow_ne_zero c hqk]
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, ← map_prod,
        Finset.prod_pow (Finset.Icc 1 (n - 1)) c (fun k ↦ 1 - ζ ^ k),
        prod_Icc_one_sub_pow_of_isPrimitiveRoot hn hζ]
    have hcoeff := congrArg (fun p : K[X] ↦ p.coeff r) hcomp
    rw [coeff_comp_C_mul_X, ← pow_mul, Polynomial.coeff_C_mul,
      coeff_prod_one_add_C_mul_X] at hcoeff
    have hseq : seqHarmonicSum (n - 1) (List.replicate r fun k ↦
        ζ ^ ((k : ℤ) * ((c : ℤ) - 1)) / QAnalogue.qInt ζ k ^ c) =
        cyclotomicQHarmonic n (List.replicate r c) ζ := by
      simp [cyclotomicQHarmonic_def, qHarmonicSum_def]
    rw [hseq] at hcoeff; exact hcoeff.symm

/-- Factorization of the nontrivial cyclotomic polynomial as the geometric sum:
$\prod_{k=1}^{n-1} (X - \zeta^k) = \sum_{j=0}^{n-1} X^j$ for any primitive $n$-th root of unity
$\zeta$ ($n > 0$) in a field $K$. -/
theorem prod_Icc_X_sub_pow_eq_geom_sum {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    ∏ k ∈ Finset.Icc 1 (n - 1), (Polynomial.X - Polynomial.C (ζ ^ k)) =
      ∑ j ∈ Finset.range n, Polynomial.X ^ j := by
  have hX : (Polynomial.X ^ n - 1 : K[X]) =
      ∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
    simpa using X_pow_sub_C_eq_prod hζ hn (one_pow n)
  have hrange : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.prod_insert (by simp), pow_zero, map_one, ← mul_geom_sum] at hX
  exact (mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : K)) hX).symm

/-- Exact closed form for $z_n(\{1\}^r; \zeta)$ over any field $K$ with $(n : K) \ne 0$:
$z_n(\{1\}^r; \zeta) = \frac{1}{n} \binom{n}{r + 1} (1 - \zeta)^r$. -/
theorem cyclotomicQHarmonic_replicate_one {K : Type*} [Field K] {n : ℕ} (hn : (n : K) ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (r : ℕ) :
    cyclotomicQHarmonic n (List.replicate r 1) ζ =
      (1 / (n : K)) * ((n.choose (r + 1) : ℕ) : K) * (1 - ζ) ^ r := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn
  have hrel := cyclotomicQHarmonic_replicate_eq_coeff hn0 hζ 1 r le_rfl
  simp only [pow_one, Nat.sub_self, mul_zero, pow_zero, map_one, one_mul] at hrel
  have hP : (∏ k ∈ Finset.Icc 1 (n - 1), (Polynomial.C (1 - ζ ^ k) + Polynomial.X : K[X])) =
      ∑ j ∈ Finset.range n, (Polynomial.X + 1 : K[X]) ^ j := by
    have hc := congrArg (fun p : K[X] ↦ p.comp (Polynomial.X + 1))
      (prod_Icc_X_sub_pow_eq_geom_sum hn0 hζ)
    simp only [Polynomial.prod_comp, Polynomial.sum_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp, Polynomial.pow_comp] at hc
    refine Eq.trans (Finset.prod_congr rfl fun k _ ↦ ?_) hc; rw [map_sub, map_one]; ring
  have hbinom : (Polynomial.X : K[X]) * ∑ j ∈ Finset.range n, (Polynomial.X + 1 : K[X]) ^ j =
      (Polynomial.X + 1 : K[X]) ^ n - 1 := by
    have h := mul_geom_sum (Polynomial.X + 1 : K[X]) n; rwa [add_sub_cancel_right] at h
  have hcoeff : (∑ j ∈ Finset.range n, (Polynomial.X + 1 : K[X]) ^ j).coeff r =
      (n.choose (r + 1) : K) := by
    have hc := congrArg (fun p : K[X] ↦ p.coeff (r + 1)) hbinom
    rwa [mul_comm (Polynomial.X : K[X]) _, Polynomial.coeff_mul_X, Polynomial.coeff_sub,
      Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero r), sub_zero,
      Polynomial.coeff_X_add_one_pow] at hc
  rw [hP, hcoeff] at hrel
  apply mul_left_cancel₀ hn; rw [hrel, ← mul_assoc, ← mul_assoc, mul_one_div_cancel hn, one_mul]

end HomogeneousAllOnes

section Witnesses

/-- Concrete $n = 1$ witness over $\mathbb{C}$: $z_1([1]; 1) = 0$ and $z_1(\varnothing; 1) = 1$. -/
theorem cyclotomicQHarmonic_one_witness :
    cyclotomicQHarmonic 1 [1] (1 : ℂ) = 0 ∧ cyclotomicQHarmonic 1 [] (1 : ℂ) = 1 :=
  ⟨cyclotomicQHarmonic_one_of_ne_nil (by simp) (1 : ℂ), cyclotomicQHarmonic_nil 1 (1 : ℂ)⟩

/-- Concrete $n = 3, r = 1$ witness for $\{1\}$ over $\mathbb{C}$:
at $\zeta_3 = e^{2\pi i / 3}$, $z_3(\{1\}; \zeta_3) = 1 - \zeta_3$. -/
theorem cyclotomicQHarmonic_three_replicate_one_witness :
    cyclotomicQHarmonic 3 (List.replicate 1 1) (Complex.exp (2 * Real.pi * Complex.I / 3)) =
      1 - Complex.exp (2 * Real.pi * Complex.I / 3) := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by decide)
  rw [cyclotomicQHarmonic_replicate_one (by norm_num : (3 : ℂ) ≠ 0) hζ 1]; norm_num

end Witnesses

end MultipleZeta

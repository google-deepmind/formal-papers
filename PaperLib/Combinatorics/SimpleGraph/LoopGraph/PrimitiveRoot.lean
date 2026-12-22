module

public import PaperLib.Combinatorics.SimpleGraph.LoopGraph.Groupoid
public import Mathlib.Data.List.PeriodicityLemma

/-!
# Walk Splitting, Periodicity, and Primitive Roots in $\pi(H)$

Develops the combinatorial word and periodicity infrastructure for `PaperLib.LoopGraph.Walk` and
minimal-length primitive roots in the fundamental groupoid $\pi(H)$:

1. **Walk splitting, Levi's lemma, and seam peeling (`PaperLib.LoopGraph.Walk.splitAt`,
   `PaperLib.LoopGraph.Walk.darts_injective`, `PaperLib.LoopGraph.ReducedWalk.exists_mul_decomp`)**:
   injective oriented-dart encoding, prefix/suffix walk splitting, Levi's decomposition on walks,
   and exact reduced concatenation seam factorization with triangle inequalities.
2. **Walk periodicity and Lyndon--Schützenberger
   (`PaperLib.LoopGraph.Walk.exists_pow_of_hasPeriod_darts`,
   `PaperLib.LoopGraph.Walk.lyndon_schutzenberger`)**: lifting Fine--Wilf periodicity
   (`List.HasPeriod.gcd`) to closed walks via oriented-dart periods.
3. **Minimal-length primitive roots (`PaperLib.LoopGraph.IsPrimitiveRoot`,
   `PaperLib.LoopGraph.primitiveRoot`)**: existence, uniqueness, torsion trichotomy (`|c| = 1` vs
   cyclically reduced `|c| ≥ 2`), power-divisibility, conjugation invariance, and inversion
   equivariance.

## Main definitions

- `PaperLib.LoopGraph.Walk.splitAt`: splitting a walk into prefix and suffix at a step index.
- `PaperLib.LoopGraph.IsPrimitiveRoot`, `PaperLib.LoopGraph.primitiveRoot`: minimal-length
  primitive root predicate and canonical choice in $\pi_1(H, v)$.

## Main results

- `PaperLib.LoopGraph.Walk.darts_injective`, `PaperLib.LoopGraph.Walk.append_eq_append_iff_le`,
  `PaperLib.LoopGraph.ReducedWalk.exists_mul_decomp`,
  `PaperLib.LoopGraph.ReducedWalk.length_mul_le`,
  `PaperLib.LoopGraph.ReducedWalk.le_length_mul_left`,
  `PaperLib.LoopGraph.ReducedWalk.le_length_mul_right`: dart injectivity, Levi's lemma, and
  reduced multiplication seam factorization.
- `PaperLib.LoopGraph.Walk.exists_pow_of_hasPeriod_darts`,
  `PaperLib.LoopGraph.Walk.isCyclicallyReduced_of_pow`,
  `PaperLib.LoopGraph.Walk.lyndon_schutzenberger`: walk periodicity and Lyndon--Schützenberger on
  closed walks.
- `PaperLib.LoopGraph.existsUnique_primitiveRoot`,
  `PaperLib.LoopGraph.isPrimitiveRoot_primitiveRoot`,
  `PaperLib.LoopGraph.IsPrimitiveRoot.eq_pow_of_pow_eq`, `PaperLib.LoopGraph.primitiveRoot_conj`,
  `PaperLib.LoopGraph.primitiveRoot_inv`, `PaperLib.LoopGraph.primitiveRoot_zpow_of_ne_one`:
  existence, uniqueness, power divisibility, and equivariance of primitive roots.

## References

- N. J. Fine and H. S. Wilf, *Uniqueness Theorems for Periodic Functions*, Proceedings of the
  American Mathematical Society (1965), doi:10.1090/s0002-9939-1965-0174934-9.
- J. R. Stallings, *Topology of finite graphs*, Inventiones mathematicae **71** (1983), 551–565,
  doi:10.1007/bf02095993.
- M. Lothaire, *Combinatorics on Words*, Cambridge University Press, 1997,
  doi:10.1017/cbo9780511566097.
- R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer, 2001,
  doi:10.1007/978-3-642-61896-3.
* Marcin Wrochna, *Homomorphism Reconfiguration via Homotopy*, arXiv:1408.2812 (2017) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace LoopGraph

section WalkSplitting

variable {V : Type*} {H : LoopGraph V}

/-- The oriented dart sequence uniquely determines a walk once endpoints agree. -/
theorem Walk.darts_injective {u v : V} :
    Function.Injective (Walk.darts : H.Walk u v → List (V × V)) := by
  intro p
  induction p with
  | nil =>
    intro q hq
    cases q with
    | nil => rfl
    | cons _ _ => simp at hq
  | @cons u x v hadj p ih =>
    intro q hq
    cases q with
    | nil => simp at hq
    | @cons _ x' _ _ q' =>
      simp only [Walk.darts_cons, List.cons.injEq, Prod.mk.injEq] at hq
      rcases hq with ⟨⟨_, rfl⟩, htl⟩
      rw [ih htl]

@[simp, grind =]
theorem Walk.darts_reverse {u v : V} :
    ∀ p : H.Walk u v, p.reverse.darts = p.darts.reverse.map Prod.swap
  | .nil => rfl
  | .cons _ p => by
    simp [Walk.reverse_cons, Walk.concat_eq_append, Walk.darts_reverse p]

/-- Auxiliary `Walk.concat` darts identity. -/
@[simp, grind =]
theorem Walk.darts_concat {u v w : V} (p : H.Walk u v) (h : H.Adj v w) :
    (p.concat h).darts = p.darts ++ [(v, w)] := by
  simp [Walk.concat_eq_append]

/-- Prefix-suffix cancellation for equal-length left factors of `Walk.append`. -/
theorem Walk.append_inj_left {u v w : V} {p₁ p₂ : H.Walk u v} {q₁ q₂ : H.Walk v w}
    (hlen : p₁.length = p₂.length) (heq : p₁.append q₁ = p₂.append q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hd : p₁.darts ++ q₁.darts = p₂.darts ++ q₂.darts := by
    simpa [Walk.darts_append] using congrArg Walk.darts heq
  have hdl : p₁.darts.length = p₂.darts.length := by simpa using hlen
  obtain ⟨hp, hq⟩ := List.append_inj hd hdl
  exact ⟨Walk.darts_injective hp, Walk.darts_injective hq⟩

/-- Levi's lemma on walks: if `p₁ ‖ q₁ = p₂ ‖ q₂` and `|p₁| ≤ |p₂|`, then `p₂ = p₁ ‖ r` and
`q₁ = r ‖ q₂` for a connecting walk `r`. -/
theorem Walk.append_eq_append_iff_le {u v₁ v₂ w : V} :
    ∀ {p₁ : H.Walk u v₁} {q₁ : H.Walk v₁ w} {p₂ : H.Walk u v₂} {q₂ : H.Walk v₂ w},
      p₁.length ≤ p₂.length → p₁.append q₁ = p₂.append q₂ →
        ∃ r : H.Walk v₁ v₂, p₂ = p₁.append r ∧ q₁ = r.append q₂
  | .nil, q₁, p₂, q₂, _, heq => ⟨p₂, rfl, by simpa using heq⟩
  | .cons _ _, _, .nil, _, hlen, _ => by simp at hlen
  | .cons (v := x₁) h₁ p₁', q₁, .cons (v := x₂) h₂ p₂', q₂, hlen, heq => by
    have hv : x₁ = x₂ := by simpa using congrArg Walk.snd heq
    subst hv
    have htl : p₁'.append q₁ = p₂'.append q₂ := by
      apply Walk.darts_injective
      have hd := congrArg Walk.darts heq
      simp only [Walk.cons_append, Walk.darts_cons, List.cons.injEq] at hd
      simpa [Walk.darts_append] using hd.2
    obtain ⟨r, hp, hq⟩ :=
      Walk.append_eq_append_iff_le (p₁ := p₁') (p₂ := p₂') (Nat.succ_le_succ_iff.mp hlen) htl
    exact ⟨r, by rw [hp, Walk.cons_append], hq⟩

/-- Equality of same-endpoint walks when an initial factorization has matching length. -/
theorem Walk.eq_of_append_eq_append_of_length_eq {u v₁ v₂ w : V}
    {p₁ : H.Walk u v₁} {q₁ : H.Walk v₁ w} {p₂ : H.Walk u v₂} {q₂ : H.Walk v₂ w}
    (hlen : p₁.length = p₂.length) (heq : p₁.append q₁ = p₂.append q₂) :
    (⟨v₁, p₁, q₁⟩ : Σ v : V, H.Walk u v × H.Walk v w) = ⟨v₂, p₂, q₂⟩ := by
  obtain ⟨r, rfl, hq⟩ := Walk.append_eq_append_iff_le (le_of_eq hlen) heq
  have hrlen : r.length = 0 := by simp at hlen; omega
  cases r with
  | nil => simp only [Walk.append_nil] at *; subst hq; rfl
  | cons _ _ => simp at hrlen

/-- Split a walk `p : H.Walk u v` at step index `n` into a midpoint `w`, prefix `u ↝ w`, and
suffix `w ↝ v`. -/
@[expose] def Walk.splitAt : ∀ {u v : V}, H.Walk u v → ℕ → Σ w : V, H.Walk u w × H.Walk w v
  | u, _, p, 0 => ⟨u, .nil, p⟩
  | u, _, .nil, _ + 1 => ⟨u, .nil, .nil⟩
  | _, _, .cons h p, n + 1 =>
    let res := Walk.splitAt p n
    ⟨res.1, .cons h res.2.1, res.2.2⟩

@[simp, grind =]
theorem Walk.splitAt_zero {u v : V} (p : H.Walk u v) : p.splitAt 0 = ⟨u, .nil, p⟩ := by
  cases p <;> rfl

@[simp, grind =]
theorem Walk.splitAt_nil {u : V} (n : ℕ) :
    (Walk.nil : H.Walk u u).splitAt n = ⟨u, .nil, .nil⟩ := by
  cases n <;> rfl

@[simp, grind =]
theorem Walk.splitAt_cons_succ {u x v : V} (h : H.Adj u x) (p : H.Walk x v) (n : ℕ) :
    (Walk.cons h p).splitAt (n + 1) =
      ⟨(p.splitAt n).1, .cons h (p.splitAt n).2.1, (p.splitAt n).2.2⟩ := rfl

@[simp, grind =]
theorem Walk.splitAt_append_eq {u v : V} (p : H.Walk u v) (n : ℕ) :
    (p.splitAt n).2.1.append (p.splitAt n).2.2 = p := by
  induction p generalizing n with
  | nil => cases n <;> rfl
  | cons _ _ ih =>
    cases n with
    | zero => rfl
    | succ n => simp [Walk.splitAt_cons_succ, ih n]

@[simp, grind =]
theorem Walk.length_splitAt_fst {u v : V} (p : H.Walk u v) (n : ℕ) :
    (p.splitAt n).2.1.length = min n p.length := by
  induction p generalizing n with
  | nil => cases n <;> simp [Walk.splitAt]
  | cons _ p ih =>
    cases n with
    | zero => simp [Walk.splitAt]
    | succ n => simp only [Walk.splitAt_cons_succ, Walk.length_cons, ih n]; omega

@[simp, grind =]
theorem Walk.length_splitAt_snd {u v : V} (p : H.Walk u v) (n : ℕ) :
    (p.splitAt n).2.2.length = p.length - n := by
  have h := congrArg Walk.length (p.splitAt_append_eq n)
  rw [Walk.length_append, Walk.length_splitAt_fst] at h
  omega

@[simp, grind =]
theorem Walk.darts_splitAt_fst {u v : V} (p : H.Walk u v) (n : ℕ) :
    (p.splitAt n).2.1.darts = p.darts.take n := by
  induction p generalizing n with
  | nil => cases n <;> simp [Walk.splitAt]
  | cons _ _ ih =>
    cases n with
    | zero => simp [Walk.splitAt]
    | succ n => simp [Walk.splitAt_cons_succ, ih n]

@[simp, grind =]
theorem Walk.darts_splitAt_snd {u v : V} (p : H.Walk u v) (n : ℕ) :
    (p.splitAt n).2.2.darts = p.darts.drop n := by
  induction p generalizing n with
  | nil => cases n <;> simp [Walk.splitAt]
  | cons _ _ ih =>
    cases n with
    | zero => simp [Walk.splitAt]
    | succ n => simp [Walk.splitAt_cons_succ, ih n]

/-- Prefix of a reduced walk produced by `Walk.splitAt` is reduced. -/
theorem Walk.IsReduced.splitAt_fst {u v : V} {p : H.Walk u v} (hp : p.IsReduced) (n : ℕ) :
    (p.splitAt n).2.1.IsReduced :=
  (p.splitAt_append_eq n ▸ hp).of_append_left

/-- Suffix of a reduced walk produced by `Walk.splitAt` is reduced. -/
theorem Walk.IsReduced.splitAt_snd {u v : V} {p : H.Walk u v} (hp : p.IsReduced) (n : ℕ) :
    (p.splitAt n).2.2.IsReduced :=
  (p.splitAt_append_eq n ▸ hp).of_append_right

/-- Splitting `a.append b` at `a.length` recovers `⟨w, a, b⟩`. -/
theorem Walk.splitAt_eq_of_append {u w v : V} (a : H.Walk u w) (b : H.Walk w v) :
    (a.append b).splitAt a.length = ⟨w, a, b⟩ := by
  apply Walk.eq_of_append_eq_append_of_length_eq
  · simp [Walk.length_append]
  · simp

/-- The split vertex at index `n < p.length` matches the tail origin of `p.darts[n]`. -/
theorem Walk.splitAt_fst_eq_darts_fst {u v : V} :
    ∀ (p : H.Walk u v) (n : ℕ) (hn : n < p.length),
      (p.splitAt n).1 = (p.darts[n]'(by simpa)).1
  | .nil, _, hn => by simp at hn
  | .cons _ _, 0, _ => rfl
  | .cons _ p, n + 1, hn => by
    simpa [Walk.splitAt_cons_succ, Walk.darts_cons] using
      Walk.splitAt_fst_eq_darts_fst p n (by simp at hn; omega)

/-- The initial dart of a positive-length walk from `u` starts at `u`. -/
theorem Walk.darts_zero_fst_of_pos {u v : V} :
    ∀ {p : H.Walk u v} (hp : 0 < p.length), (p.darts[0]'(by simpa)).1 = u
  | .nil, hp => by simp at hp
  | .cons _ _, _ => rfl

/-- Penultimate vertex of `p.append q` equals `q.penultimate` when `q` is nonempty. -/
theorem Walk.penultimate_append_of_not_nil {u v w : V} (p : H.Walk u v) {q : H.Walk v w}
    (hq : ¬q.Nil) : (p.append q).penultimate = q.penultimate := by
  rw [← Walk.snd_reverse (p.append q), Walk.reverse_append,
    Walk.snd_append_of_not_nil (p := q.reverse), Walk.snd_reverse]
  · cases q with
    | nil => exact (hq trivial).elim
    | cons h' q' =>
      rw [Walk.reverse_cons, Walk.concat_eq_append]
      cases q'.reverse <;> simp

private def peelCommonPrefix [DecidableEq V] {v : V} :
    ∀ {u w : V}, H.Walk v u → H.Walk v w → Σ x : V, H.Walk v x × H.Walk x u × H.Walk x w
  | _, _, .nil, b => ⟨v, .nil, .nil, b⟩
  | _, _, a, .nil => ⟨v, .nil, a, .nil⟩
  | _, _, .cons (v := x₁) h₁ a', .cons (v := x₂) h₂ b' =>
    if hx : x₁ = x₂ then
      let res := peelCommonPrefix a' (hx ▸ b')
      ⟨res.1, .cons h₁ res.2.1, res.2.2⟩
    else
      ⟨v, .nil, .cons h₁ a', .cons h₂ b'⟩

private lemma peelCommonPrefix_cons_eq [DecidableEq V] {u x v w : V}
    (h₁ : H.Adj u x) (h₂ : H.Adj u x) (a' : H.Walk x v) (b' : H.Walk x w) :
    peelCommonPrefix (.cons h₁ a') (.cons h₂ b') =
      ⟨(peelCommonPrefix a' b').1, .cons h₁ (peelCommonPrefix a' b').2.1,
        (peelCommonPrefix a' b').2.2⟩ := by
  rw [peelCommonPrefix, dite_eq_left rfl]

private lemma peelCommonPrefix_cons_ne [DecidableEq V] {u x₁ x₂ v w : V} (hx : x₁ ≠ x₂)
    (h₁ : H.Adj u x₁) (h₂ : H.Adj u x₂) (a' : H.Walk x₁ v) (b' : H.Walk x₂ w) :
    peelCommonPrefix (.cons h₁ a') (.cons h₂ b') =
      ⟨u, .nil, .cons h₁ a', .cons h₂ b'⟩ := by
  rw [peelCommonPrefix, dite_eq_right hx]

private lemma peelCommonPrefix_spec [DecidableEq V] {v u w : V} (a : H.Walk v u) (b : H.Walk v w)
    (ha : a.IsReduced) (hb : b.IsReduced) :
    let res := peelCommonPrefix a b
    a = res.2.1.append res.2.2.1 ∧ b = res.2.1.append res.2.2.2 ∧
      (res.2.2.1.reverse.append res.2.2.2).IsReduced := by
  induction a with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, rfl, Walk.isReduced_nil _⟩
    | cons _ _ => exact ⟨rfl, rfl, by simpa [peelCommonPrefix] using hb⟩
  | @cons _ x₁ _ h₁ a' ih =>
    cases b with
    | nil =>
      exact ⟨rfl, rfl, by simpa [peelCommonPrefix] using (Walk.isReduced_reverse_iff _).mpr ha⟩
    | @cons _ x₂ _ h₂ b' =>
      by_cases hx : x₁ = x₂
      · subst hx
        have ha' : a'.IsReduced := ha.of_append_right (p := .cons h₁ .nil)
        have hb' : b'.IsReduced := hb.of_append_right (p := .cons h₂ .nil)
        obtain ⟨h1, h2, hred⟩ := ih b' ha' hb'
        rw [peelCommonPrefix_cons_eq h₁ h₂ a' b']
        exact ⟨congrArg (Walk.cons h₁) h1, congrArg (Walk.cons h₁) h2, hred⟩
      · rw [peelCommonPrefix_cons_ne hx h₁ h₂ a' b']
        refine ⟨rfl, rfl, (Walk.isReduced_append_iff _ _).mpr ?_⟩
        refine ⟨(Walk.isReduced_reverse_iff _).mpr ha, hb, fun _ _ ↦ ?_⟩
        simpa [Walk.penultimate_reverse] using hx

private lemma exists_mul_decomp_aux {u v w : V} {A : ReducedWalk H u v} {B : ReducedWalk H v w}
    {x : V} {k : H.Walk v x} {a' : H.Walk x u} {b' : H.Walk x w}
    (ha : A.walk = a'.reverse.append k.reverse) (hb : B.walk = k.append b')
    (hred : (a'.reverse.append b').IsReduced) :
    (A.mul B).walk = a'.reverse.append b' := by
  rw [ReducedWalk.walk_mul, ha, hb, Walk.append_assoc, ← Walk.append_assoc k.reverse k b']
  have hhom : (a'.reverse.append ((k.reverse.append k).append b')).Homotopic
      (a'.reverse.append b') := by
    have h0 := ((Walk.Homotopic.reverse_append_self k).append_right b').append_left a'.reverse
    rwa [Walk.nil_append] at h0
  exact (Walk.eq_reduce_of_isReduced_of_homotopic hred hhom.symm).symm

/-- Exact seam factorization of a reduced multiplication `A.mul B` in $\pi(H)$: `A` and `B`
cancel a shared stem `k : H.Walk v x`, leaving reduced remainders `a'` and `b'` whose raw
concatenation `a'⁻¹ ‖ b'` equals `(A.mul B).walk`. -/
theorem ReducedWalk.exists_mul_decomp {u v w : V} (A : ReducedWalk H u v)
    (B : ReducedWalk H v w) :
    ∃ (x : V) (k : H.Walk v x) (a' : H.Walk x u) (b' : H.Walk x w),
      A.walk = a'.reverse.append k.reverse ∧ B.walk = k.append b' ∧
        (a'.reverse.append b').IsReduced ∧ (A.mul B).walk = a'.reverse.append b' := by
  classical
  obtain ⟨ha, hb, hred⟩ :=
    peelCommonPrefix_spec A.walk.reverse B.walk ((Walk.isReduced_reverse_iff _).mpr A.isReduced)
      B.isReduced
  have hA : A.walk = (peelCommonPrefix A.walk.reverse B.walk).2.2.1.reverse.append
      (peelCommonPrefix A.walk.reverse B.walk).2.1.reverse := by
    have := congrArg Walk.reverse ha; simpa [Walk.reverse_append] using this
  exact ⟨_, _, _, _, hA, hb, hred, exists_mul_decomp_aux hA hb hred⟩

/-- Subadditivity of walk length under reduced multiplication `A.mul B`. -/
theorem ReducedWalk.length_mul_le {u v w : V} (A : ReducedWalk H u v) (B : ReducedWalk H v w) :
    (A.mul B).walk.length ≤ A.walk.length + B.walk.length := by
  simpa [ReducedWalk.walk_mul, Walk.length_append] using
    Walk.length_reduce_le (A.walk.append B.walk)

/-- Reverse triangle inequality on the left for reduced multiplication length. -/
theorem ReducedWalk.le_length_mul_left {u v w : V} (A : ReducedWalk H u v)
    (B : ReducedWalk H v w) : A.walk.length ≤ (A.mul B).walk.length + B.walk.length := by
  have := ReducedWalk.length_mul_le (A.mul B) B.inv
  simpa [ReducedWalk.mul_assoc] using this

/-- Reverse triangle inequality on the right for reduced multiplication length. -/
theorem ReducedWalk.le_length_mul_right {u v w : V} (A : ReducedWalk H u v)
    (B : ReducedWalk H v w) : B.walk.length ≤ (A.mul B).walk.length + A.walk.length := by
  have h := ReducedWalk.length_mul_le A.inv (A.mul B)
  rw [← ReducedWalk.mul_assoc, ReducedWalk.inv_mul, ReducedWalk.id_mul, ReducedWalk.walk_inv,
    Walk.length_reverse, Nat.add_comm] at h
  exact h

end WalkSplitting

section WalkPeriodicity

variable {V : Type*} {H : LoopGraph V}

private lemma walk_pow_succ_right {y : V} (r : H.Walk y y) (k : ℕ) :
    r.pow (k + 1) = (r.pow k).append r := by
  induction k with
  | zero => simp [Walk.pow_succ, Walk.pow_zero]
  | succ k ih =>
    rw [Walk.pow_succ]; nth_rw 1 [ih]; rw [← Walk.append_assoc, ← Walk.pow_succ]

/-- Periodic-dart shift of `(r.pow k).darts` with period `r.length`. -/
theorem Walk.darts_pow_hasPeriod {y : V} (r : H.Walk y y) (k : ℕ) :
    (r.pow k).darts.HasPeriod r.length := by
  cases k with
  | zero => simp [Walk.pow_zero]
  | succ k =>
    dsimp only [List.HasPeriod]
    nth_rw 1 [Walk.pow_succ]
    nth_rw 1 [Walk.pow_succ]
    rw [walk_pow_succ_right]
    simp only [Walk.darts_append, List.take_left' (Walk.length_darts r), ← List.append_assoc]
    exact List.prefix_append _ _

/-- Modular indexing formula for `(r.pow k).darts[i]?`. -/
theorem Walk.darts_pow_getElem? {y : V} (r : H.Walk y y) (hr : 0 < r.length) :
    ∀ (k i : ℕ), i < k * r.length → (r.pow k).darts[i]? = r.darts[i % r.length]?
  | 0, _, hi => by rw [Nat.zero_mul] at hi; omega
  | k + 1, i, hi => by
    rw [Walk.pow_succ, Walk.darts_append]
    by_cases hir : i < r.length
    · rw [List.getElem?_append_left (by simpa), Nat.mod_eq_of_lt hir]
    · rw [List.getElem?_append_right (by simpa using le_of_not_gt hir), Walk.length_darts]
      have hsub : i - r.length < k * r.length := by rw [Nat.succ_mul] at hi; omega
      rw [Walk.darts_pow_getElem? r hr k (i - r.length) hsub,
        Nat.mod_eq_sub_mod (le_of_not_gt hir)]

/-- Any nonempty closed walk whose oriented-dart list has a divisor period `p` is an exact walk
power `r.pow (c.length / p)` of a closed walk `r` of length `p`. -/
theorem Walk.exists_pow_of_hasPeriod_darts {y : V} {c : H.Walk y y} (hc : c ≠ .nil) {p : ℕ}
    (hp : 0 < p) (hdvd : p ∣ c.length) (hper : c.darts.HasPeriod p) :
    ∃ r : H.Walk y y, r.length = p ∧ c = r.pow (c.length / p) := by
  have hclen : 0 < c.length := by cases c with | nil => exact (hc rfl).elim | cons _ _ => simp
  have hp_le : p ≤ c.length := Nat.le_of_dvd hclen hdvd
  have hkmul : (c.length / p) * p = c.length := Nat.div_mul_cancel hdvd
  by_cases hpc : p = c.length
  · subst hpc; refine ⟨c, rfl, ?_⟩; simp [Nat.div_self hclen, Walk.pow_succ]
  · have hplt : p < c.length := lt_of_le_of_ne hp_le hpc
    have hidx : c.darts[p]? = c.darts[0]? := by
      have h1 := (List.hasPeriod_iff_getElem?.mp hper) 0 (by rw [Walk.length_darts]; omega)
      simpa using h1.symm
    rcases hsplit : c.splitAt p with ⟨y', r, r_tail⟩
    have hy' : y' = y := by
      have h1 : (c.splitAt p).1 = y' := by rw [hsplit]
      rw [← h1, Walk.splitAt_fst_eq_darts_fst c p hplt]
      have h0 : (c.darts[0]'(by simpa)).1 = y := Walk.darts_zero_fst_of_pos hclen
      have hp0 : c.darts[p]'(by simpa) = c.darts[0]'(by simpa) := by
        apply Option.some_injective
        rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
        exact hidx
      rw [hp0, h0]
    subst hy'
    have hrlen : r.length = p := by
      have h := Walk.length_splitAt_fst c p
      rw [hsplit] at h; dsimp only at h; omega
    have hrdarts : r.darts = c.darts.take p := by
      have h := Walk.darts_splitAt_fst c p
      rw [hsplit] at h; exact h
    refine ⟨r, hrlen, Walk.darts_injective ?_⟩
    apply List.ext_getElem?
    intro i
    by_cases hi : i < c.length
    · rw [Walk.darts_pow_getElem? r (hrlen ▸ hp) (c.length / p) i (by rw [hrlen, hkmul]; exact hi)]
      have hmod := hper.getElem?_mod p i c.darts (by simpa)
      rw [← hmod, hrlen, hrdarts, List.getElem?_take_of_lt (Nat.mod_lt i hp)]
    · have hi1 : c.darts.length ≤ i := by simpa using le_of_not_gt hi
      have hi2 : (r.pow (c.length / p)).darts.length ≤ i := by
        simpa [Walk.length_pow, hrlen, hkmul] using le_of_not_gt hi
      rw [List.getElem?_eq_none hi1, List.getElem?_eq_none hi2]

/-- Cyclically reduced powers inherit cyclically reduced factors. -/
theorem Walk.isCyclicallyReduced_of_pow {y : V} {d : H.Walk y y} (_hd : d ≠ .nil) {k : ℕ}
    (hk : 1 ≤ k) (hcr : (d.pow k).IsCyclicallyReduced) : d.IsCyclicallyReduced := by
  rcases hk.eq_or_lt with rfl | hkgt
  · simpa [Walk.pow_succ] using hcr
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
    have hp2 : d.pow (2 + k') = (d.append d).append (d.pow k') := by
      rw [Walk.pow_add, Walk.pow_succ, Walk.pow_succ, Walk.pow_zero, Walk.append_nil]
    have hdd : (d.append d).IsReduced := by rw [hp2] at hcr; exact hcr.1.of_append_left
    exact ⟨hdd.of_append_left, hdd⟩

/-- Raw **Lyndon--Schützenberger theorem** on nonempty closed walks: if `a ‖ b = b ‖ a` in
`H.Walk y y`, both `a` and `b` are positive powers of a common closed walk `d : H.Walk y y`. -/
theorem Walk.lyndon_schutzenberger {y : V} {a b : H.Walk y y} (ha : a ≠ .nil) (hb : b ≠ .nil)
    (heq : a.append b = b.append a) :
    ∃ (d : H.Walk y y) (m n : ℕ), 1 ≤ m ∧ 1 ≤ n ∧ a = d.pow m ∧ b = d.pow n := by
  let w := a.append b
  have hal : 0 < a.length := by cases a with | nil => exact (ha rfl).elim | cons _ _ => simp
  have hbl : 0 < b.length := by cases b with | nil => exact (hb rfl).elim | cons _ _ => simp
  have hd_eq : a.darts ++ b.darts = b.darts ++ a.darts := by
    simpa [Walk.darts_append] using congrArg Walk.darts heq
  have hpa : w.darts.HasPeriod a.length := by
    dsimp only [List.HasPeriod, w]
    rw [Walk.darts_append, List.take_left' (Walk.length_darts a), hd_eq]
    nth_rw 1 [← hd_eq]
    rw [← List.append_assoc]
    exact List.prefix_append _ _
  have hpb : w.darts.HasPeriod b.length := by
    dsimp only [List.HasPeriod, w]
    rw [Walk.darts_append, hd_eq, List.take_left' (Walk.length_darts b)]
    nth_rw 2 [← hd_eq]
    rw [← List.append_assoc]
    exact List.prefix_append _ _
  have hlen : a.length + b.length - a.length.gcd b.length ≤ w.darts.length := by
    simp only [Walk.length_darts, w, Walk.length_append]; omega
  have hpg : w.darts.HasPeriod (a.length.gcd b.length) := hpa.gcd hpb hlen
  have hg_pos : 0 < a.length.gcd b.length := Nat.gcd_pos_of_pos_left b.length hal
  have hgdvd_a : a.length.gcd b.length ∣ a.length := Nat.gcd_dvd_left _ _
  have hgdvd_b : a.length.gcd b.length ∣ b.length := Nat.gcd_dvd_right _ _
  have hgdvd_w : a.length.gcd b.length ∣ w.length := by
    simpa [w, Walk.length_append] using Nat.dvd_add hgdvd_a hgdvd_b
  have hwne : w ≠ .nil := fun h ↦ by have := congrArg Walk.length h; simp [w] at this; omega
  obtain ⟨d, hdlen, hw_pow⟩ := Walk.exists_pow_of_hasPeriod_darts hwne hg_pos hgdvd_w hpg
  let m := a.length / (a.length.gcd b.length)
  let n := b.length / (a.length.gcd b.length)
  have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hal hgdvd_a) hg_pos
  have hn_pos : 1 ≤ n := Nat.div_pos (Nat.le_of_dvd hbl hgdvd_b) hg_pos
  have hm_mul : m * d.length = a.length := by rw [hdlen]; exact Nat.div_mul_cancel hgdvd_a
  have hdiv_w : w.length / (a.length.gcd b.length) = m + n := by
    rw [← Nat.mul_right_inj hg_pos.ne', Nat.mul_div_cancel' hgdvd_w, Nat.mul_add]
    dsimp only [m, n]
    rw [Nat.mul_div_cancel' hgdvd_a, Nat.mul_div_cancel' hgdvd_b]
    exact Walk.length_append a b
  have hsplit : w = (d.pow m).append (d.pow n) := by
    rw [hw_pow, ← Walk.pow_add, hdiv_w]
  have ⟨ha_eq, hb_eq⟩ := Walk.append_inj_left (by simp [hm_mul]) hsplit.symm
  exact ⟨d, m, n, hm_pos, hn_pos, ha_eq.symm, hb_eq.symm⟩

end WalkPeriodicity

section PrimitiveRoot

variable {V : Type*} {H : LoopGraph V}

private lemma walk_pow_nil {y : V} : ∀ k : ℕ, (Walk.nil : H.Walk y y).pow k = .nil
  | 0 => rfl
  | k + 1 => by simp [Walk.pow_succ, walk_pow_nil k]

/-- `R : Pi1 H v` is a *primitive root* of `C : Pi1 H v` if `C = R ^ k` for some `k ≥ 1` and `R`
has minimum reduced walk length among all such positive roots of `C`. Unlike exponent-maximizing
roots, this remains well-defined in the presence of order-$2$ self-loop torsion. -/
@[expose] def IsPrimitiveRoot {v : V} (C R : Pi1 H v) : Prop :=
  (∃ k : ℕ, 1 ≤ k ∧ C = R ^ k) ∧
    ∀ R' : Pi1 H v, (∃ k' : ℕ, 1 ≤ k' ∧ C = R' ^ k') → R.walk.length ≤ R'.walk.length

theorem isPrimitiveRoot_def {v : V} (C R : Pi1 H v) :
    IsPrimitiveRoot C R =
      ((∃ k : ℕ, 1 ≤ k ∧ C = R ^ k) ∧
        ∀ R' : Pi1 H v, (∃ k' : ℕ, 1 ≤ k' ∧ C = R' ^ k') → R.walk.length ≤ R'.walk.length) := rfl

theorem isPrimitiveRoot_iff {v : V} {C R : Pi1 H v} :
    IsPrimitiveRoot C R ↔
      (∃ k : ℕ, 1 ≤ k ∧ C = R ^ k) ∧
        ∀ R' : Pi1 H v, (∃ k' : ℕ, 1 ≤ k' ∧ C = R' ^ k') → R.walk.length ≤ R'.walk.length :=
  Iff.rfl

private lemma walk_of_pi1_eq_conj {x y : V} (s : ReducedWalk H x y) (c : Pi1 H y) :
    s.mul (c.mul s.inv) = ReducedWalk.ofWalk (s.walk.append (c.walk.append s.walk.reverse)) := by
  rw [ReducedWalk.ofWalk_append, ReducedWalk.ofWalk_append, ReducedWalk.ofWalk_reverse,
    ReducedWalk.ofWalk_walk, ReducedWalk.ofWalk_walk]

/-- Conjugation commutes with natural powers in $\pi_1(H)$. -/
theorem Pi1.conj_pow {x y : V} (s : ReducedWalk H x y) (c : Pi1 H y) :
    ∀ k : ℕ, (s.mul (c.mul s.inv) : Pi1 H x) ^ k = s.mul ((c ^ k : Pi1 H y).mul s.inv)
  | 0 => by simp [Pi1.one_eq]
  | k + 1 => by
    rw [pow_succ', pow_succ', Pi1.mul_eq, Pi1.mul_eq, Pi1.conj_pow s c k]
    simp only [ReducedWalk.mul_assoc]
    rw [← ReducedWalk.mul_assoc s.inv, ReducedWalk.inv_mul, ReducedWalk.id_mul]

/-- Conjugation commutes with integer powers in $\pi_1(H)$. -/
theorem Pi1.conj_zpow {x y : V} (s : ReducedWalk H x y) (c : Pi1 H y) (z : ℤ) :
    (s.mul (c.mul s.inv) : Pi1 H x) ^ z = s.mul ((c ^ z : Pi1 H y).mul s.inv) := by
  cases z with
  | ofNat n => simpa using Pi1.conj_pow s c n
  | negSucc n =>
    simp only [zpow_negSucc, ← inv_pow, ← Pi1.conj_pow s]
    congr 1
    rw [Pi1.inv_eq, ReducedWalk.inv_mul_rev, ReducedWalk.inv_mul_rev, ReducedWalk.inv_inv,
      ReducedWalk.mul_assoc, ← Pi1.inv_eq]

private lemma mul_conj_cancel_left {u v : V} (p : ReducedWalk H u v) (z : Pi1 H v) :
    p.inv.mul ((p.mul (z.mul p.inv)).mul p) = z := by
  simp only [ReducedWalk.mul_assoc, ReducedWalk.inv_mul, ReducedWalk.mul_id]
  rw [← ReducedWalk.mul_assoc p.inv, ReducedWalk.inv_mul, ReducedWalk.id_mul]

private lemma mul_conj_cancel_right {u v : V} (p : ReducedWalk H u v) (z : Pi1 H u) :
    p.mul ((p.inv.mul (z.mul p)).mul p.inv) = z := by
  simp only [ReducedWalk.mul_assoc, ReducedWalk.mul_inv, ReducedWalk.mul_id]
  rw [← ReducedWalk.mul_assoc p, ReducedWalk.mul_inv, ReducedWalk.id_mul]

/-- Explicit core-stem decomposition of positive powers of elements with core length at least
`2`. -/
theorem Walk.pow_walk_of_two_le_core {v : V} {R : Pi1 H v}
    (hlen : 2 ≤ (R.walk.reducedCore R.isReduced).length) {k : ℕ} (hk : 1 ≤ k) :
    (R ^ k).walk = (R.walk.reducedCoreStem R.isReduced).append
      (((R.walk.reducedCore R.isReduced).pow k).append
        (R.walk.reducedCoreStem R.isReduced).reverse) := by
  let s := ReducedWalk.mk (Walk.reducedCoreStem_isReduced R.isReduced)
  let c : Pi1 H (R.walk.reducedCoreVertex R.isReduced) :=
    ReducedWalk.mk (Walk.reducedCore_isReducedCore R.isReduced).1
  have hR_raw : s.walk.append (c.walk.append s.walk.reverse) = R.walk :=
    (Walk.eq_reducedCore_decomp R.isReduced).symm
  have hR_eq : R = s.mul (c.mul s.inv) := by
    apply ReducedWalk.ext
    rw [walk_of_pi1_eq_conj, ReducedWalk.walk_ofWalk, hR_raw,
      Walk.reduce_eq_self_of_isReduced R.isReduced]
  have hcr : c.walk.IsCyclicallyReduced :=
    (Walk.reducedCore_isReducedCore R.isReduced).isCyclicallyReduced_of_two_le hlen
  have hred_conj : (s.walk.append ((c.walk.pow k).append s.walk.reverse)).IsReduced :=
    Walk.isReduced_conj_pow_of_two_le (hR_raw.symm ▸ R.isReduced)
      (Walk.reducedCore_isReducedCore R.isReduced) hlen hk
  have hc_pow : (c ^ k).walk = c.walk.pow k := by
    have hc_ofWalk : c = ReducedWalk.ofWalk c.walk := (ReducedWalk.ofWalk_walk c).symm
    conv_lhs => rw [hc_ofWalk]
    exact Walk.ReducedWalk.ofWalk_pow_eq_pow hcr k
  conv_lhs =>
    rw [hR_eq, Pi1.conj_pow, walk_of_pi1_eq_conj, ReducedWalk.walk_ofWalk, hc_pow,
      Walk.reduce_eq_self_of_isReduced hred_conj]
  rfl

/-- Any nontrivial `C : Pi1 H v` has reduced core length either `1` or at least `2`. -/
theorem Walk.core_length_one_or_two_le {v : V} {C : Pi1 H v} (hC : C ≠ 1) :
    (C.walk.reducedCore C.isReduced).length = 1 ∨
      2 ≤ (C.walk.reducedCore C.isReduced).length := by
  have hne : C.walk.reducedCore C.isReduced ≠ .nil := by
    intro h0; apply hC; apply ReducedWalk.ext
    have hde := Walk.eq_reducedCore_decomp C.isReduced
    rw [h0, Walk.nil_append] at hde
    have hhom : C.walk.Homotopic .nil := by rw [hde]; exact Walk.Homotopic.self_append_reverse _
    exact (Walk.eq_reduce_of_isReduced_of_homotopic C.isReduced hhom).trans
      ((Walk.reduce_nil v).trans (Pi1.walk_one H v).symm)
  have hpos : 0 < (C.walk.reducedCore C.isReduced).length := by
    cases h : C.walk.reducedCore C.isReduced with
    | nil => exact (hne h).elim
    | cons _ _ => simp
  omega

/-- Any element with core length `1` has order dividing `2`, so `R ^ k` depends only on
`k % 2`. -/
theorem Pi1.pow_eq_one_or_self_of_core_length_one {v : V} {R : Pi1 H v}
    (h1 : (R.walk.reducedCore R.isReduced).length = 1) (k : ℕ) :
    R ^ k = if k % 2 = 0 then 1 else R := by
  have hpow2 : R ^ (2 : ℕ) = 1 := by
    rw [sq]; exact Walk.loop_core_mul_self_eq_one R.isReduced h1
  have hdiv : k = 2 * (k / 2) + k % 2 := by omega
  conv_lhs => rw [hdiv, pow_add, pow_mul, hpow2, one_pow, one_mul]
  rcases Nat.mod_two_eq_zero_or_one k with hm | hm <;> simp [hm]

private lemma root_eq_of_core_length_one {v : V} {C R' : Pi1 H v} (hC : C ≠ 1)
    (hlen : (C.walk.reducedCore C.isReduced).length = 1) {k' : ℕ} (hk' : 1 ≤ k')
    (heq : C = R' ^ k') : R' = C := by
  by_cases hR'1 : R' = 1
  · subst hR'1; rw [one_pow] at heq; exact (hC heq).elim
  rcases Walk.core_length_one_or_two_le hR'1 with h1 | h2
  · rw [Pi1.pow_eq_one_or_self_of_core_length_one h1 k'] at heq
    split_ifs at heq
    · exact (hC heq).elim
    · exact heq.symm
  · have hpow := Walk.pow_walk_of_two_le_core h2 hk'
    rw [← heq] at hpow
    have hcr' : ((R'.walk.reducedCore R'.isReduced).pow k').IsCyclicallyReduced := by
      have hcr := (Walk.reducedCore_isReducedCore R'.isReduced).isCyclicallyReduced_of_two_le h2
      rw [Walk.isCyclicallyReduced_iff]
      exact ⟨hcr.isReduced_pow k', by simpa [← Walk.pow_add] using hcr.isReduced_pow (k' + k')⟩
    have huniq := Walk.reducedCore_decomp_unique C.isReduced hcr'.isReducedCore hpow
    have hlen_c := congrArg (fun d : Σ y, H.Walk v y × H.Walk y y ↦ d.2.2.length) huniq
    simp only [Walk.length_pow] at hlen_c
    nlinarith

private lemma core_pow_match_unpack {v y₁ y₂ : V} {s₁ : H.Walk v y₁} {s₂ : H.Walk v y₂}
    {c₁ : H.Walk y₁ y₁} {d₀ : H.Walk y₂ y₂} {w : H.Walk v v} {k' : ℕ}
    (hd₀ : d₀.IsCyclicallyReduced) (hw : w = s₂.append (d₀.append s₂.reverse))
    (huniq : (⟨y₁, s₁, c₁⟩ : Σ y : V, H.Walk v y × H.Walk y y) = ⟨y₂, s₂, d₀.pow k'⟩) :
    ∃ d : H.Walk y₁ y₁,
      d.IsCyclicallyReduced ∧ w = s₁.append (d.append s₁.reverse) ∧ c₁ = d.pow k' := by
  cases huniq
  exact ⟨d₀, hd₀, hw, rfl⟩

private lemma root_core_match_of_pow_two_le {v : V} {C R' : Pi1 H v} (hC : C ≠ 1)
    (hC2 : 2 ≤ (C.walk.reducedCore C.isReduced).length) {k' : ℕ} (hk' : 1 ≤ k')
    (heq : C = R' ^ k') :
    2 ≤ (R'.walk.reducedCore R'.isReduced).length ∧
      ∃ d : H.Walk (C.walk.reducedCoreVertex C.isReduced) (C.walk.reducedCoreVertex C.isReduced),
        d.IsCyclicallyReduced ∧
          R'.walk = (C.walk.reducedCoreStem C.isReduced).append
            (d.append (C.walk.reducedCoreStem C.isReduced).reverse) ∧
          C.walk.reducedCore C.isReduced = d.pow k' := by
  have hR'1 : R' ≠ 1 := by rintro rfl; rw [one_pow] at heq; exact hC heq
  rcases Walk.core_length_one_or_two_le hR'1 with hR1 | hR2
  · rw [Pi1.pow_eq_one_or_self_of_core_length_one hR1 k'] at heq
    split_ifs at heq with hm
    · exact (hC heq).elim
    · subst heq; omega
  · refine ⟨hR2, ?_⟩
    have hpow' := Walk.pow_walk_of_two_le_core hR2 hk'
    rw [← heq] at hpow'
    have hcr' : ((R'.walk.reducedCore R'.isReduced).pow k').IsCyclicallyReduced := by
      have hcr := (Walk.reducedCore_isReducedCore R'.isReduced).isCyclicallyReduced_of_two_le hR2
      rw [Walk.isCyclicallyReduced_iff]
      exact ⟨hcr.isReduced_pow k', by simpa [← Walk.pow_add] using hcr.isReduced_pow (k' + k')⟩
    exact core_pow_match_unpack
      ((Walk.reducedCore_isReducedCore R'.isReduced).isCyclicallyReduced_of_two_le hR2)
      (Walk.eq_reducedCore_decomp R'.isReduced)
      (Walk.reducedCore_decomp_unique C.isReduced hcr'.isReducedCore hpow').symm

private lemma isReduced_stem_append_factor {v y : V} {s : H.Walk v y} {c r : H.Walk y y}
    {k : ℕ} (hk : 1 ≤ k) (hc_two : 2 ≤ c.length) (hr_cy : r.IsCyclicallyReduced)
    (hcr : c = r.pow k) (hs_red : s.IsReduced) (hC_de : (s.append (c.append s.reverse)).IsReduced) :
    (s.append (r.append s.reverse)).IsReduced := by
  have hC_orig := hC_de
  have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hpref : s.append (c.append s.reverse) =
      s.append ((r.append (r.pow (k - 1))).append s.reverse) := by
    conv_lhs => rw [hcr, hk', Walk.pow_succ]
  rw [hpref] at hC_de
  have hrne : r ≠ .nil := by rintro rfl; rw [walk_pow_nil] at hcr; subst hcr; simp at hc_two
  have hrnil : ¬r.Nil := by cases r with | nil => exact (hrne rfl).elim | cons _ _ => simp
  have hcne : c ≠ .nil := fun h ↦ by simp [h] at hc_two
  have hcnil : ¬c.Nil := by cases c with | nil => exact (hcne rfl).elim | cons _ _ => simp
  have hl_orig := (Walk.isReduced_append_iff _ _).mp hC_orig
  have hr_s := (Walk.isReduced_append_iff _ _).mp ((Walk.isReduced_append_iff _ _).mp hC_de).2.1
  refine Walk.isReduced_append_of_isReduced hs_red
    (Walk.isReduced_append_of_isReduced hr_cy.1 hr_s.2.1 fun _ hsrev ↦ ?_) fun hs _ ↦ ?_
  · rw [← Walk.pow_penultimate_of_ne_nil hrne hk, ← hcr]
    exact ((Walk.isReduced_append_iff c s.reverse).mp hC_orig.of_append_right).2.2 hcnil hsrev
  · rw [Walk.snd_append_of_not_nil hrnil, ← Walk.pow_snd_of_ne_nil hrne hk, ← hcr,
      ← Walk.snd_append_of_not_nil hcnil s.reverse]
    have hcs_nil : ¬(c.append s.reverse).Nil := by
      cases c with | nil => exact (hcne rfl).elim | cons _ _ => simp
    exact hl_orig.2.2 hs hcs_nil

private lemma ne_one_of_two_le_core {v : V} {C : Pi1 H v}
    (h2 : 2 ≤ (C.walk.reducedCore C.isReduced).length) : C ≠ 1 := by
  rintro rfl
  have hlen := congrArg Walk.length (Walk.eq_reducedCore_decomp (1 : Pi1 H v).isReduced)
  simp only [Pi1.walk_one, Walk.length_nil, Walk.length_append, Walk.length_reverse] at hlen
  omega

private lemma pow_ne_one_of_two_le_core {v : V} {C : Pi1 H v}
    (h2 : 2 ≤ (C.walk.reducedCore C.isReduced).length) {k : ℕ} (hk : 1 ≤ k) : C ^ k ≠ 1 := by
  intro h0
  have := congrArg (fun x : Pi1 H v ↦ x.walk.length) h0
  rw [Walk.pow_walk_of_two_le_core h2 hk] at this
  simp only [Pi1.walk_one, Walk.length_nil, Walk.length_append, Walk.length_pow] at this
  nlinarith [hk, h2]

/-- Minimal period of a cyclically reduced closed walk `c` of length `≥ 2`. -/
private lemma existsUnique_min_period {y : V} {c : H.Walk y y} (hc : c.IsReducedCore)
    (hlen : 2 ≤ c.length) :
    ∃ r : H.Walk y y, r.IsCyclicallyReduced ∧ 2 ≤ r.length ∧
      (∃ k : ℕ, 1 ≤ k ∧ c = r.pow k) ∧
      ∀ {d : H.Walk y y} {k' : ℕ}, 1 ≤ k' → c = d.pow k' → ∃ m : ℕ, 1 ≤ m ∧ d = r.pow m := by
  have hcne : c ≠ .nil := fun h ↦ by simp [h] at hlen
  have hcpos : 0 < c.length := by omega
  let P : ℕ → Prop := fun p ↦ 0 < p ∧ p ∣ c.length ∧ c.darts.HasPeriod p
  have hP_nonempty : ∃ p, P p := ⟨c.length, hcpos, dvd_refl _, by simp⟩
  classical
  let p₀ := Nat.find hP_nonempty
  have hp₀ : P p₀ := Nat.find_spec hP_nonempty
  have hp₀_min : ∀ p, P p → p₀ ≤ p := fun p hp ↦ Nat.find_min' hP_nonempty hp
  obtain ⟨r, hrlen, hcr⟩ := Walk.exists_pow_of_hasPeriod_darts hcne hp₀.1 hp₀.2.1 hp₀.2.2
  have hr_ne : r ≠ .nil := fun h ↦ by simp [h] at hrlen; exact Nat.ne_of_gt hp₀.1 hrlen.symm
  have hk_pos : 1 ≤ c.length / p₀ := Nat.div_pos (Nat.le_of_dvd hcpos hp₀.2.1) hp₀.1
  have hr_cy : r.IsCyclicallyReduced :=
    Walk.isCyclicallyReduced_of_pow hr_ne hk_pos (hcr ▸ hc.isCyclicallyReduced_of_two_le hlen)
  have hr_two : 2 ≤ r.length := by
    by_contra hlt
    have hr1 : r.length = 1 := by omega
    cases r with
    | nil => simp at hr1
    | cons h r' =>
      cases r' with
      | nil => exact (((Walk.isReduced_cons_cons_iff h h .nil).mp hr_cy.2).1 rfl).elim
      | cons _ _ => simp at hr1
  refine ⟨r, hr_cy, hr_two, ⟨c.length / p₀, hk_pos, hcr⟩, fun {d k'} hk' hcd ↦ ?_⟩
  have hdne : d ≠ .nil := by rintro rfl; rw [walk_pow_nil] at hcd; exact hcne hcd
  have hdpos : 0 < d.length := by cases d with | nil => exact (hdne rfl).elim | cons _ _ => simp
  have hlen_cd : c.length = k' * d.length := by rw [hcd, Walk.length_pow]
  have hddvd : d.length ∣ c.length := ⟨k', by rw [Nat.mul_comm] at hlen_cd; exact hlen_cd⟩
  have hdper : c.darts.HasPeriod d.length := hcd ▸ Walk.darts_pow_hasPeriod d k'
  have hpg : p₀ ∣ d.length := by
    rcases eq_or_lt_of_le (Nat.le_of_dvd hcpos hp₀.2.1) with hpeq | hplt
    · rcases eq_or_lt_of_le (Nat.le_of_dvd hcpos hddvd) with hdeq | _
      · rw [hpeq, hdeq]
      · have := hp₀_min d.length ⟨hdpos, hddvd, hdper⟩; omega
    · rcases eq_or_lt_of_le (Nat.le_of_dvd hcpos hddvd) with hdeq | hdlt
      · rw [hdeq]; exact hp₀.2.1
      · have hp2 : 2 ≤ c.length / p₀ := by
          have := Nat.div_mul_cancel hp₀.2.1
          rcases (show c.length / p₀ = 0 ∨ c.length / p₀ = 1 ∨ 2 ≤ c.length / p₀ by omega)
            with h0 | h1 | h2
          · rw [h0, zero_mul] at this; omega
          · rw [h1, one_mul] at this; omega
          · exact h2
        have hd2 : 2 ≤ k' := by
          rcases (show k' = 0 ∨ k' = 1 ∨ 2 ≤ k' by omega) with h0 | h1 | h2
          · omega
          · subst h1; simp at hlen_cd; omega
          · exact h2
        have hp_half : 2 * p₀ ≤ c.length := by
          have := Nat.mul_le_mul_right p₀ hp2; rw [Nat.div_mul_cancel hp₀.2.1] at this; omega
        have hd_half : 2 * d.length ≤ c.length := by
          have := Nat.mul_le_mul_left d.length hd2; rw [Nat.mul_comm] at hlen_cd; omega
        have hle := hp₀_min (p₀.gcd d.length)
          ⟨Nat.gcd_pos_of_pos_left d.length hp₀.1, (Nat.gcd_dvd_left p₀ d.length).trans hp₀.2.1,
            hp₀.2.2.gcd hdper (by rw [Walk.length_darts]; omega)⟩
        have heqg : p₀.gcd d.length = p₀ := le_antisymm (Nat.gcd_le_left d.length hp₀.1) hle
        exact heqg ▸ Nat.gcd_dvd_right p₀ d.length
  let m := d.length / p₀
  have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hdpos hpg) hp₀.1
  refine ⟨m, hm_pos, Walk.darts_injective ?_⟩
  have hm_mul : m * r.length = d.length := by rw [hrlen]; exact Nat.div_mul_cancel hpg
  apply List.ext_getElem?
  intro i
  by_cases hi : i < d.length
  · rw [Walk.darts_pow_getElem? r (hrlen ▸ hp₀.1) m i (by rw [hm_mul]; exact hi)]
    have hci : i < c.length := lt_of_lt_of_le hi (Nat.le_of_dvd hcpos hddvd)
    have hpref_d : c.darts[i]? = d.darts[i]? := by
      rw [hcd, Walk.darts_pow_getElem? d hdpos k' i (by rw [← hlen_cd]; exact hci),
        Nat.mod_eq_of_lt hi]
    have hpref_r : c.darts[i]? = r.darts[i % r.length]? := by
      rw [hcr, Walk.darts_pow_getElem? r (hrlen ▸ hp₀.1) (c.length / p₀) i
        (by rw [hrlen, Nat.div_mul_cancel hp₀.2.1]; exact hci)]
    rw [← hpref_d, hpref_r]
  · have hi1 : d.darts.length ≤ i := by simpa using le_of_not_gt hi
    have hi2 : (r.pow m).darts.length ≤ i := by
      simpa [Walk.length_pow, hm_mul] using le_of_not_gt hi
    rw [List.getElem?_eq_none hi1, List.getElem?_eq_none hi2]

private lemma two_le_length_diff_pow {v : V} (R₀ : Pi1 H v) {m : ℕ} (hm : 1 ≤ m)
    (hpow : R₀ ^ m ≠ 1) :
    R₀.walk.length ≤ (R₀ ^ m).walk.length ∧
      (2 ≤ (R₀.walk.reducedCore R₀.isReduced).length →
        R₀.walk.length = (R₀ ^ m).walk.length → m = 1) := by
  have hR₀1 : R₀ ≠ 1 := by rintro rfl; rw [one_pow] at hpow; exact hpow rfl
  rcases Walk.core_length_one_or_two_le hR₀1 with h1 | h2
  · rw [Pi1.pow_eq_one_or_self_of_core_length_one h1 m] at hpow ⊢
    split_ifs at hpow ⊢
    · exact (hpow rfl).elim
    · exact ⟨le_rfl, fun h _ ↦ by omega⟩
  · have hpow_w := Walk.pow_walk_of_two_le_core h2 hm
    have hR₀_w := Walk.eq_reducedCore_decomp R₀.isReduced
    refine ⟨?_, fun _ heq ↦ ?_⟩
    · nth_rw 1 [hR₀_w]; rw [hpow_w]
      simp only [Walk.length_append, Walk.length_pow, Walk.length_reverse]
      nlinarith [hm, h2]
    · nth_rw 1 [hR₀_w] at heq; rw [hpow_w] at heq
      simp only [Walk.length_append, Walk.length_pow, Walk.length_reverse] at heq
      nlinarith [hm, h2]

private lemma core_pow_two_le_data {v : V} {C : Pi1 H v} (hC : C ≠ 1)
    (h2 : 2 ≤ (C.walk.reducedCore C.isReduced).length) :
    ∃ R : Pi1 H v,
      (∃ k₀ : ℕ, 1 ≤ k₀ ∧ C = R ^ k₀) ∧
      (2 ≤ (R.walk.reducedCore R.isReduced).length) ∧
      (∀ (R' : Pi1 H v) {k' : ℕ}, 1 ≤ k' → C = R' ^ k' → ∃ m : ℕ, 1 ≤ m ∧ R' = R ^ m) := by
  let y := C.walk.reducedCoreVertex C.isReduced
  let s := C.walk.reducedCoreStem C.isReduced
  let c := C.walk.reducedCore C.isReduced
  have hs_red : s.IsReduced := Walk.reducedCoreStem_isReduced C.isReduced
  obtain ⟨r, hr_cy, hr_two, ⟨k₀, hk₀, hcr⟩, hmin⟩ :=
    existsUnique_min_period (Walk.reducedCore_isReducedCore C.isReduced) h2
  have hC_de : (s.append (c.append s.reverse)).IsReduced := by
    have := Walk.eq_reducedCore_decomp C.isReduced; exact this ▸ C.isReduced
  let S : ReducedWalk H v y := ReducedWalk.mk hs_red
  let R₀ : Pi1 H y := ReducedWalk.mk hr_cy.1
  let R : Pi1 H v := ReducedWalk.mk (isReduced_stem_append_factor hk₀ h2 hr_cy hcr hs_red hC_de)
  have hR₀_ofWalk : R₀ = ReducedWalk.ofWalk r := (ReducedWalk.ofWalk_walk R₀).symm
  have hR_eq : R = S.mul (R₀.mul S.inv) := by
    apply ReducedWalk.ext; rw [walk_of_pi1_eq_conj, ReducedWalk.walk_ofWalk]
    exact (Walk.reduce_eq_self_of_isReduced R.isReduced).symm
  have hC_eq : C = R ^ k₀ := by
    rw [hR_eq, Pi1.conj_pow]
    apply ReducedWalk.ext
    rw [walk_of_pi1_eq_conj, ReducedWalk.walk_ofWalk, show (R₀ ^ k₀).walk = r.pow k₀ by
        rw [hR₀_ofWalk]; exact Walk.ReducedWalk.ofWalk_pow_eq_pow hr_cy k₀,
      show S.walk = s from rfl, ← hcr, Walk.reduce_eq_self_of_isReduced hC_de]
    exact Walk.eq_reducedCore_decomp C.isReduced
  have huniq_R := Walk.reducedCore_decomp_unique R.isReduced hr_cy.isReducedCore
    (show R.walk = s.append (r.append s.reverse) from rfl)
  have hR_two : 2 ≤ (R.walk.reducedCore R.isReduced).length := by
    have hl := congrArg (fun d : Σ y, H.Walk v y × H.Walk y y ↦ d.2.2.length) huniq_R
    simpa [← hl] using hr_two
  refine ⟨R, ⟨k₀, hk₀, hC_eq⟩, hR_two, fun R' k' hk' heq ↦ ?_⟩
  obtain ⟨_, d, _, hR'_walk, hcd_pow⟩ := root_core_match_of_pow_two_le hC h2 hk' heq
  obtain ⟨m, hm, hdr⟩ := hmin hk' hcd_pow
  refine ⟨m, hm, ReducedWalk.ext ?_⟩
  rw [hR_eq, Pi1.conj_pow, walk_of_pi1_eq_conj, ReducedWalk.walk_ofWalk,
    show (R₀ ^ m).walk = r.pow m by
      rw [hR₀_ofWalk]; exact Walk.ReducedWalk.ofWalk_pow_eq_pow hr_cy m,
    show S.walk = s from rfl, ← hdr]
  have hd_red : (s.append (d.append s.reverse)).IsReduced := hR'_walk ▸ R'.isReduced
  rw [Walk.reduce_eq_self_of_isReduced hd_red, ← hR'_walk]

/-- **Existence and uniqueness of minimal-length primitive roots** in $\pi_1(H, v)$. -/
theorem existsUnique_primitiveRoot {v : V} {C : Pi1 H v} (hC : C ≠ 1) :
    ∃! R : Pi1 H v, IsPrimitiveRoot C R := by
  rcases Walk.core_length_one_or_two_le hC with h1 | h2
  · refine ⟨C, ⟨⟨1, le_rfl, by simp⟩, fun R' ⟨k', hk', heq⟩ ↦ ?_⟩, fun R ⟨⟨k, hk, hcr⟩, _⟩ ↦ ?_⟩
    · rw [root_eq_of_core_length_one hC h1 hk' heq]
    · exact root_eq_of_core_length_one hC h1 hk hcr
  · obtain ⟨R, ⟨k₀, hk₀, hC_eq⟩, hR_two, hroot_div⟩ := core_pow_two_le_data hC h2
    have hR_min : ∀ R' : Pi1 H v, (∃ k' : ℕ, 1 ≤ k' ∧ C = R' ^ k') →
        R.walk.length ≤ R'.walk.length := fun R' ⟨k', hk', heq⟩ ↦ by
      obtain ⟨m, hm, rfl⟩ := hroot_div R' hk' heq
      exact (two_le_length_diff_pow R hm fun h0 ↦ hC (by rw [heq, h0, one_pow])).1
    refine ⟨R, ⟨⟨k₀, hk₀, hC_eq⟩, hR_min⟩, fun R' ⟨⟨k', hk', heq⟩, hR'_min⟩ ↦ ?_⟩
    obtain ⟨m, hm, hR'_pow⟩ := hroot_div R' hk' heq
    obtain ⟨hle, hm1⟩ := two_le_length_diff_pow R hm fun h0 ↦ hC (by rw [heq, hR'_pow, h0, one_pow])
    have hm_eq : m = 1 := hm1 hR_two (le_antisymm hle (hR'_pow ▸ hR'_min R ⟨k₀, hk₀, hC_eq⟩))
    rw [hR'_pow, hm_eq, pow_one]

/-- The canonical minimal-length primitive root of `C : Pi1 H v` (returns `1` if `C = 1`). -/
@[expose] noncomputable def primitiveRoot {v : V} (C : Pi1 H v) : Pi1 H v :=
  @dite _ (C = 1) (Classical.propDecidable _)
    (fun _ ↦ 1) (fun h ↦ Classical.choose (existsUnique_primitiveRoot h))

theorem primitiveRoot_def {v : V} (C : Pi1 H v) :
    primitiveRoot C =
      @dite _ (C = 1) (Classical.propDecidable _)
        (fun _ ↦ 1) (fun h ↦ Classical.choose (existsUnique_primitiveRoot h)) := rfl

@[simp]
theorem primitiveRoot_one (v : V) : primitiveRoot (1 : Pi1 H v) = 1 := by
  rw [primitiveRoot_def]; simp

/-- Whenever `C ≠ 1`, `primitiveRoot C` satisfies `IsPrimitiveRoot C (primitiveRoot C)`. -/
theorem isPrimitiveRoot_primitiveRoot {v : V} {C : Pi1 H v} (hC : C ≠ 1) :
    IsPrimitiveRoot C (primitiveRoot C) := by
  dsimp only [primitiveRoot]
  split_ifs with h
  · exact (hC h).elim
  · exact (Classical.choose_spec (existsUnique_primitiveRoot h)).1

/-- Uniqueness: any `R` satisfying `IsPrimitiveRoot C R` (with `C ≠ 1`) equals `primitiveRoot C`. -/
theorem IsPrimitiveRoot.eq {v : V} {C R : Pi1 H v} (hC : C ≠ 1) (hR : IsPrimitiveRoot C R) :
    R = primitiveRoot C := by
  dsimp only [primitiveRoot]
  split_ifs with h
  · exact (hC h).elim
  · exact (Classical.choose_spec (existsUnique_primitiveRoot h)).2 R hR

/-- `primitiveRoot C ≠ 1` whenever `C ≠ 1`. -/
theorem primitiveRoot_ne_one {v : V} {C : Pi1 H v} (hC : C ≠ 1) : primitiveRoot C ≠ 1 := by
  rintro h1
  obtain ⟨k, _, hc⟩ := (isPrimitiveRoot_primitiveRoot hC).1
  rw [h1, one_pow] at hc
  exact hC hc

/-- Positive-power decomposition `C = primitiveRoot C ^ k` (`1 ≤ k`) for `C ≠ 1`. -/
theorem exists_pow_primitiveRoot {v : V} {C : Pi1 H v} (hC : C ≠ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ C = primitiveRoot C ^ k :=
  (isPrimitiveRoot_primitiveRoot hC).1

/-- Minimal-length property: `primitiveRoot C` is no longer than `C`. -/
theorem primitiveRoot_length_le {v : V} (C : Pi1 H v) :
    (primitiveRoot C).walk.length ≤ C.walk.length := by
  by_cases hC : C = 1
  · subst hC; simp
  · exact (isPrimitiveRoot_primitiveRoot hC).2 C ⟨1, le_rfl, (pow_one C).symm⟩

/-- Core-length-1 torsion elements equal their own primitive root. -/
theorem primitiveRoot_eq_self_of_core_length_one {v : V} {C : Pi1 H v} (hC : C ≠ 1)
    (hlen : (C.walk.reducedCore C.isReduced).length = 1) : primitiveRoot C = C := by
  refine (IsPrimitiveRoot.eq hC ⟨⟨1, le_rfl, by simp⟩, fun R' ⟨k', hk', heq⟩ ↦ ?_⟩).symm
  rw [root_eq_of_core_length_one hC hlen hk' heq]

/-- Every positive root `R₀` with `C = R₀ ^ k₀` (`1 ≤ k₀`, `C ≠ 1`) is a positive power of
`primitiveRoot C`. -/
theorem IsPrimitiveRoot.eq_pow_of_pow_eq {v : V} {C R₀ : Pi1 H v} (hC : C ≠ 1) {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (heq : C = R₀ ^ k₀) : ∃ m : ℕ, 1 ≤ m ∧ R₀ = primitiveRoot C ^ m := by
  rcases Walk.core_length_one_or_two_le hC with h1 | h2
  · rw [primitiveRoot_eq_self_of_core_length_one hC h1, root_eq_of_core_length_one hC h1 hk₀ heq]
    exact ⟨1, le_rfl, by simp⟩
  · obtain ⟨R, ⟨k₁, hk₁, hC_eq⟩, _, hroot_div⟩ := core_pow_two_le_data hC h2
    have hR_prim : R = primitiveRoot C := by
      refine IsPrimitiveRoot.eq hC ⟨⟨k₁, hk₁, hC_eq⟩, fun R' ⟨k', hk', heq'⟩ ↦ ?_⟩
      obtain ⟨m, hm, rfl⟩ := hroot_div R' hk' heq'
      exact (two_le_length_diff_pow R hm fun h0 ↦ hC (by rw [heq', h0, one_pow])).1
    rw [← hR_prim]
    exact hroot_div R₀ hk₀ heq

/-- If `C` has reduced core length at least `2`, so does `primitiveRoot C`. -/
theorem core_two_le_primitiveRoot {v : V} {C : Pi1 H v}
    (h2 : 2 ≤ (C.walk.reducedCore C.isReduced).length) :
    2 ≤ ((primitiveRoot C).walk.reducedCore (primitiveRoot C).isReduced).length := by
  have hC1 : C ≠ 1 := ne_one_of_two_le_core h2
  obtain ⟨m, _, hC_eq⟩ := exists_pow_primitiveRoot hC1
  by_contra hlt
  rcases Walk.core_length_one_or_two_le (primitiveRoot_ne_one hC1) with h1 | h2r
  · rw [Pi1.pow_eq_one_or_self_of_core_length_one h1 m] at hC_eq
    split_ifs at hC_eq
    · exact hC1 hC_eq
    · have hclen := congrArg (fun x : Pi1 H v ↦ (x.walk.reducedCore x.isReduced).length) hC_eq
      omega
  · exact hlt h2r

/-- Conjugation equivariance: `primitiveRoot (p * C * p⁻¹) = p * primitiveRoot C * p⁻¹`. -/
theorem primitiveRoot_conj {u v : V} (p : ReducedWalk H u v) {C : Pi1 H v} (hC : C ≠ 1) :
    primitiveRoot (p.mul (C.mul p.inv)) = p.mul ((primitiveRoot C).mul p.inv) := by
  have hconj_ne : p.mul (C.mul p.inv) ≠ 1 := fun h1 ↦ hC <| by
    rw [← mul_conj_cancel_left p C, h1]; simp [Pi1.one_eq, ReducedWalk.inv_mul]
  obtain ⟨k, hk, hC_pow⟩ := exists_pow_primitiveRoot hC
  let R := primitiveRoot C
  let R' := p.mul (R.mul p.inv)
  let P := primitiveRoot (p.mul (C.mul p.inv))
  obtain ⟨m, hm, hconj_pow⟩ := exists_pow_primitiveRoot hconj_ne
  obtain ⟨t₁, ht₁, hR'_pow⟩ := IsPrimitiveRoot.eq_pow_of_pow_eq hconj_ne hk
    (show p.mul (C.mul p.inv) = R' ^ k by rw [hC_pow, ← Pi1.conj_pow])
  obtain ⟨t₂, ht₂, hP'_pow⟩ := IsPrimitiveRoot.eq_pow_of_pow_eq hC hm (by
    have hinv_conj := Pi1.conj_pow p.inv P m
    simp only [ReducedWalk.inv_inv] at hinv_conj
    rw [hinv_conj, ← hconj_pow, mul_conj_cancel_left])
  have hR1 : R ≠ 1 := primitiveRoot_ne_one hC
  rcases Walk.core_length_one_or_two_le hR1 with h1 | h2
  · have hPne : P ≠ 1 := primitiveRoot_ne_one hconj_ne
    have ht₂' : p.inv.mul (P.mul p) = R ^ t₂ := hP'_pow
    rw [Pi1.pow_eq_one_or_self_of_core_length_one h1 t₂] at ht₂'
    split_ifs at ht₂'
    · exfalso; apply hPne
      rw [← mul_conj_cancel_right p P, ht₂', Pi1.one_eq, ReducedWalk.id_mul, ReducedWalk.mul_inv]
      rfl
    · calc P = p.mul ((p.inv.mul (P.mul p)).mul p.inv) := (mul_conj_cancel_right p P).symm
        _ = R' := by rw [ht₂']
  · have hR_eq : R = R ^ (t₂ * t₁) := by
      have hconjP : P = p.mul ((p.inv.mul (P.mul p)).mul p.inv) :=
        (mul_conj_cancel_right p P).symm
      have hR'_eq : R' = p.mul ((R ^ (t₂ * t₁)).mul p.inv) := by
        calc R' = P ^ t₁ := hR'_pow
          _ = (p.mul ((p.inv.mul (P.mul p)).mul p.inv)) ^ t₁ := by rw [← hconjP]
          _ = p.mul (((p.inv.mul (P.mul p)) ^ t₁).mul p.inv) := Pi1.conj_pow p _ t₁
          _ = p.mul ((R ^ (t₂ * t₁)).mul p.inv) := by rw [hP'_pow, ← pow_mul]
      simpa [R', mul_conj_cancel_left] using congrArg (fun z : Pi1 H u ↦ p.inv.mul (z.mul p)) hR'_eq
    have htprod : t₂ * t₁ = 1 :=
      (two_le_length_diff_pow R (Nat.mul_pos ht₂ ht₁) (hR_eq ▸ hR1)).2 h2
        (congrArg (fun x : Pi1 H v ↦ x.walk.length) hR_eq)
    change P = R'
    rw [hR'_pow, Nat.eq_one_of_mul_eq_one_left htprod, pow_one]

/-- Inversion equivariance of `primitiveRoot`: `primitiveRoot C⁻¹ = (primitiveRoot C)⁻¹`. -/
theorem primitiveRoot_inv {v : V} {C : Pi1 H v} (hC : C ≠ 1) :
    primitiveRoot C⁻¹ = (primitiveRoot C)⁻¹ := by
  have hCinv : C⁻¹ ≠ 1 := fun h ↦ hC (inv_eq_one.mp h)
  let R := primitiveRoot C
  let P := primitiveRoot C⁻¹
  obtain ⟨k, hk, hC_pow⟩ := exists_pow_primitiveRoot hC
  obtain ⟨m, hm, hCi_pow⟩ := exists_pow_primitiveRoot hCinv
  obtain ⟨t₁, ht₁, hR_pow⟩ := IsPrimitiveRoot.eq_pow_of_pow_eq hCinv hk
    (show C⁻¹ = (R⁻¹) ^ k by rw [inv_pow, ← hC_pow])
  obtain ⟨t₂, ht₂, hP_pow⟩ := IsPrimitiveRoot.eq_pow_of_pow_eq hC hm
    (show C = (P⁻¹) ^ m by rw [inv_pow, ← hCi_pow, inv_inv])
  have hR1 : R ≠ 1 := primitiveRoot_ne_one hC
  rcases Walk.core_length_one_or_two_le hR1 with h1 | h2
  · have hPne : P⁻¹ ≠ 1 := fun h ↦ primitiveRoot_ne_one hCinv (inv_eq_one.mp h)
    rw [Pi1.pow_eq_one_or_self_of_core_length_one h1 t₂] at hP_pow
    split_ifs at hP_pow
    · exact (hPne hP_pow).elim
    · calc P = (P⁻¹)⁻¹ := (inv_inv P).symm
        _ = R⁻¹ := by rw [hP_pow]
  · have hR_eq : R = R ^ (t₂ * t₁) := by
      calc R = (R⁻¹)⁻¹ := (inv_inv R).symm
        _ = (P ^ t₁)⁻¹ := by rw [hR_pow]
        _ = (P⁻¹) ^ t₁ := (inv_pow P t₁).symm
        _ = (R ^ t₂) ^ t₁ := by rw [hP_pow]
        _ = R ^ (t₂ * t₁) := (pow_mul R t₂ t₁).symm
    have htprod : t₂ * t₁ = 1 :=
      (two_le_length_diff_pow R (Nat.mul_pos ht₂ ht₁) (hR_eq ▸ hR1)).2 h2
        (congrArg (fun x : Pi1 H v ↦ x.walk.length) hR_eq)
    change P = R⁻¹
    rw [hR_pow, Nat.eq_one_of_mul_eq_one_left htprod, pow_one]

/-- When `C` has cyclically reduced core (`≥ 2`), positive powers preserve its primitive root. -/
theorem primitiveRoot_pow {v : V} {C : Pi1 H v}
    (h2 : 2 ≤ (C.walk.reducedCore C.isReduced).length) {k : ℕ} (hk : 1 ≤ k) :
    primitiveRoot (C ^ k) = primitiveRoot C := by
  have hC1 : C ≠ 1 := ne_one_of_two_le_core h2
  have hCk_ne : C ^ k ≠ 1 := pow_ne_one_of_two_le_core h2 hk
  obtain ⟨m, hm, hC_eq⟩ := exists_pow_primitiveRoot hC1
  obtain ⟨t₁, ht₁, hR_pow⟩ :=
    IsPrimitiveRoot.eq_pow_of_pow_eq hCk_ne (Nat.mul_pos hm hk) (by rw [hC_eq, pow_mul])
  obtain ⟨t₂, ht₂, hP_pow⟩ :=
    IsPrimitiveRoot.eq_pow_of_pow_eq hC1 (Nat.mul_pos ht₁ hm) (by rw [hC_eq, hR_pow, pow_mul])
  have hR_eq : primitiveRoot C = primitiveRoot C ^ (t₂ * t₁) := by
    calc primitiveRoot C = primitiveRoot (C ^ k) ^ t₁ := hR_pow
      _ = (primitiveRoot C ^ t₂) ^ t₁ := by rw [hP_pow]
      _ = primitiveRoot C ^ (t₂ * t₁) := (pow_mul _ _ _).symm
  have htprod : t₂ * t₁ = 1 :=
    (two_le_length_diff_pow _ (Nat.mul_pos ht₂ ht₁) (hR_eq ▸ primitiveRoot_ne_one hC1)).2
      (core_two_le_primitiveRoot h2) (congrArg (fun x : Pi1 H v ↦ x.walk.length) hR_eq)
  rw [hR_pow, Nat.eq_one_of_mul_eq_one_left htprod, pow_one]

/-- Integer power of `primitiveRoot` equals itself or inverse whenever core length `≥ 2`. -/
theorem primitiveRoot_zpow_of_two_le {v : V} {R : Pi1 H v}
    (h2 : 2 ≤ (R.walk.reducedCore R.isReduced).length)
    (hprim : IsPrimitiveRoot R R) {z : ℤ} (hz : z ≠ 0) :
    primitiveRoot (R ^ z) = if 0 ≤ z then R else R⁻¹ := by
  have hRp : primitiveRoot R = R := (hprim.eq (ne_one_of_two_le_core h2)).symm
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact (hz rfl).elim
    | succ n =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast, Nat.cast_nonneg, ↓reduceIte]
      rw [primitiveRoot_pow h2 (Nat.succ_pos n), hRp]
  | negSucc n =>
    simp only [zpow_negSucc, show ¬((Int.negSucc n : ℤ) ≥ 0) by omega, ↓reduceIte]
    rw [primitiveRoot_inv (pow_ne_one_of_two_le_core h2 (Nat.succ_pos n)),
      primitiveRoot_pow h2 (Nat.succ_pos n), hRp]

/-- Every nontrivial primitive root satisfies `IsPrimitiveRoot R R`. -/
theorem isPrimitiveRoot_self_of_ne_one {v : V} {C : Pi1 H v} (hC : C ≠ 1) :
    IsPrimitiveRoot (primitiveRoot C) (primitiveRoot C) := by
  obtain ⟨k, hk, hC_pow⟩ := exists_pow_primitiveRoot hC
  refine ⟨⟨1, le_rfl, (pow_one _).symm⟩, fun R' ⟨k', hk', hR'⟩ ↦ ?_⟩
  apply (isPrimitiveRoot_primitiveRoot hC).2 R'
  exact ⟨k' * k, Nat.mul_pos hk' hk, by rw [hC_pow, hR', pow_mul]⟩

/-- Idempotence of `primitiveRoot`: `primitiveRoot (primitiveRoot C) = primitiveRoot C`. -/
@[simp]
theorem primitiveRoot_primitiveRoot {v : V} (C : Pi1 H v) :
    primitiveRoot (primitiveRoot C) = primitiveRoot C := by
  by_cases hC : C = 1
  · subst hC; simp
  · exact ((isPrimitiveRoot_self_of_ne_one hC).eq (primitiveRoot_ne_one hC)).symm

/-- Integer power of `primitiveRoot C` (`C ≠ 1`): whenever `primitiveRoot C ^ z ≠ 1`, its
primitive root equals `primitiveRoot C` (if `0 ≤ z`) or `(primitiveRoot C)⁻¹` (if `z < 0`). -/
theorem primitiveRoot_zpow_of_ne_one {v : V} {C : Pi1 H v} (hC : C ≠ 1) {z : ℤ}
    (hz : primitiveRoot C ^ z ≠ 1) :
    primitiveRoot (primitiveRoot C ^ z) =
      if 0 ≤ z then primitiveRoot C else (primitiveRoot C)⁻¹ := by
  have hR1 : primitiveRoot C ≠ 1 := primitiveRoot_ne_one hC
  rcases Walk.core_length_one_or_two_le hR1 with h1 | h2
  · have hinv : (primitiveRoot C)⁻¹ = primitiveRoot C := by
      calc (primitiveRoot C)⁻¹ = 1 * (primitiveRoot C)⁻¹ := (one_mul _).symm
        _ = (primitiveRoot C ^ 2) * (primitiveRoot C)⁻¹ := by
            rw [Pi1.pow_eq_one_or_self_of_core_length_one h1 2]; rfl
        _ = primitiveRoot C := by rw [sq, mul_assoc, mul_inv_cancel, mul_one]
    have hRz : primitiveRoot C ^ z = primitiveRoot C := by
      cases z with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast, zpow_natCast] at hz ⊢
        rw [Pi1.pow_eq_one_or_self_of_core_length_one h1 n] at hz ⊢
        split_ifs at hz ⊢
        · exact (hz rfl).elim
        · rfl
      | negSucc n =>
        rw [zpow_negSucc, Pi1.pow_eq_one_or_self_of_core_length_one h1 (n + 1)] at hz ⊢
        split_ifs at hz ⊢
        · simp at hz
        · exact hinv
    rw [hRz, primitiveRoot_primitiveRoot]; split_ifs <;> simp [hinv]
  · have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    exact primitiveRoot_zpow_of_two_le h2 (isPrimitiveRoot_self_of_ne_one hC) hz0

end PrimitiveRoot

end LoopGraph

end PaperLib

end

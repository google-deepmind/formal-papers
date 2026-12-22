module

public import PaperLib.Algebra.Lie.LyndonShirshov.FreeBasis
public import TauCeti.Algebra.Lie.Quotient

/-!
# Lie Contexts, Special Normal `S`-Words, and Lie Gröbner–Shirshov Bases

This module defines the foundational data and predicates for Shirshov's Composition-Diamond
theory in `FreeLieAlgebra R X` over a commutative ring `R` and linearly ordered alphabet `X`:

1. **Lie contexts (`FreeLieAlgebra.evalCtx`)**: one-hole non-associative bracketing contexts
   `List (Bool × FreeMagma X)`, associative evaluation, and ideal containment.
2. **Special normal `S`-words (`FreeLieAlgebra.specialNormalWord`)**: Shirshov's special
   bracketing `[a s b]_{\bar s}` and explicit three-letter evaluations for `x > y > z`.
3. **Lie Gröbner–Shirshov bases (`FreeLieAlgebra.IsLieGrobnerShirshovBasis`)**: monic sets
   (`FreeLieAlgebra.IsLieMonicSet`), intersection/inclusion Lie compositions
   (`FreeLieAlgebra.lieIntersectionComp`, `FreeLieAlgebra.lieInclusionComp`), `(S, w)`-triviality
   (`FreeLieAlgebra.lieTrivialMod`, `FreeLieAlgebra.IsLieTrivialMod`), and the `S`-irreducible
   Lyndon–Shirshov family (`FreeLieAlgebra.lieIrrIdx`, `FreeLieAlgebra.lieIrrElem`,
   `FreeLieAlgebra.lieIrrSet`).

## Main declarations

- `FreeLieAlgebra.evalCtx`, `FreeLieAlgebra.specialNormalWord`,
  `FreeLieAlgebra.specialNormalWord_one_of_gt_gt`,
  `FreeLieAlgebra.specialNormalWord_of_one_gt_gt`, `FreeLieAlgebra.IsNormalSWord`.
- `FreeLieAlgebra.IsLieMonicSet`, `FreeLieAlgebra.lieIntersectionComp`,
  `FreeLieAlgebra.lieInclusionComp`, `FreeLieAlgebra.lieTrivialMod`,
  `FreeLieAlgebra.IsLieTrivialMod`, `FreeLieAlgebra.IsLieGrobnerShirshovBasis`,
  `FreeLieAlgebra.IsLieGrobnerShirshovBasis.intersection_trivial_of_freeMonoid`.
- `FreeLieAlgebra.lieIrrIdx`, `FreeLieAlgebra.lieIrrElem`, `FreeLieAlgebra.lieIrrSet`.

## References

* Yuqun Chen, Yu Li, Qingyan Tang, *Gröbner-Shirshov bases for some Lie algebras*,
  arXiv:1305.4546 (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

namespace FreeLieAlgebra

/-! ### Lie contexts, special normal `S`-words, compositions, and Lie GSBs -/

section Contexts

/-- Evaluate a one-hole bracketing context `ctx : List (Bool × FreeMagma X)` on a Lie polynomial
`s : FreeLieAlgebra R X`, folding `(false, sib)` to `⁅word R sib, ·⁆` and `(true, sib)` to
`⁅·, word R sib⁆`. -/
noncomputable def evalCtx (R : Type*) [CommRing R] {X : Type*} :
    List (Bool × FreeMagma X) → FreeLieAlgebra R X → FreeLieAlgebra R X
  | [], s => s
  | (false, sib) :: rest, s => ⁅TauCeti.FreeLieAlgebra.word R sib, evalCtx R rest s⁆
  | (true, sib) :: rest, s => ⁅evalCtx R rest s, TauCeti.FreeLieAlgebra.word R sib⁆

lemma evalCtx_def (R : Type*) [CommRing R] {X : Type*}
    (ctx : List (Bool × FreeMagma X)) (s : FreeLieAlgebra R X) :
    evalCtx R ctx s = match ctx with
      | [] => s
      | (false, sib) :: rest => ⁅TauCeti.FreeLieAlgebra.word R sib, evalCtx R rest s⁆
      | (true, sib) :: rest => ⁅evalCtx R rest s, TauCeti.FreeLieAlgebra.word R sib⁆ := by
  cases ctx with | nil => rfl | cons p _ => rcases p with ⟨dir, _⟩; cases dir <;> rfl

@[simp] lemma evalCtx_nil (R : Type*) [CommRing R] {X : Type*} (s : FreeLieAlgebra R X) :
    evalCtx R [] s = s := rfl

@[simp] lemma evalCtx_cons_false (R : Type*) [CommRing R] {X : Type*} (sib : FreeMagma X)
    (rest : List (Bool × FreeMagma X)) (s : FreeLieAlgebra R X) :
    evalCtx R ((false, sib) :: rest) s =
      ⁅TauCeti.FreeLieAlgebra.word R sib, evalCtx R rest s⁆ := rfl

@[simp] lemma evalCtx_cons_true (R : Type*) [CommRing R] {X : Type*} (sib : FreeMagma X)
    (rest : List (Bool × FreeMagma X)) (s : FreeLieAlgebra R X) :
    evalCtx R ((true, sib) :: rest) s =
      ⁅evalCtx R rest s, TauCeti.FreeLieAlgebra.word R sib⁆ := rfl

@[simp] lemma evalCtx_append (R : Type*) [CommRing R] {X : Type*}
    (ctx₁ ctx₂ : List (Bool × FreeMagma X)) (s : FreeLieAlgebra R X) :
    evalCtx R (ctx₁ ++ ctx₂) s = evalCtx R ctx₁ (evalCtx R ctx₂ s) := by
  induction ctx₁ with
  | nil => rfl
  | cons p _ ih => rcases p with ⟨dir, _⟩; cases dir <;> simp [ih]

@[simp] lemma evalCtx_word (R : Type*) [CommRing R] {X : Type*}
    (ctx : List (Bool × FreeMagma X)) (t : FreeMagma X) :
    evalCtx R ctx (TauCeti.FreeLieAlgebra.word R t) =
      TauCeti.FreeLieAlgebra.word R (FreeMonoid.plugCtx ctx t) := by
  induction ctx with
  | nil => rfl
  | cons p _ ih => rcases p with ⟨dir, _⟩; cases dir <;> simp [ih]

@[simp] lemma evalCtx_zero (R : Type*) [CommRing R] {X : Type*}
    (ctx : List (Bool × FreeMagma X)) : evalCtx R ctx 0 = 0 := by
  induction ctx with | nil => rfl | cons p _ ih => rcases p with ⟨dir, _⟩; cases dir <;> simp [ih]

lemma evalCtx_add (R : Type*) [CommRing R] {X : Type*} (ctx : List (Bool × FreeMagma X))
    (s₁ s₂ : FreeLieAlgebra R X) :
    evalCtx R ctx (s₁ + s₂) = evalCtx R ctx s₁ + evalCtx R ctx s₂ := by
  induction ctx with
  | nil => rfl
  | cons p _ ih => rcases p with ⟨dir, _⟩; cases dir <;> simp [ih, lie_add, add_lie]

lemma evalCtx_smul (R : Type*) [CommRing R] {X : Type*} (ctx : List (Bool × FreeMagma X))
    (c : R) (s : FreeLieAlgebra R X) : evalCtx R ctx (c • s) = c • evalCtx R ctx s := by
  induction ctx with
  | nil => rfl
  | cons p _ ih => rcases p with ⟨dir, _⟩; cases dir <;> simp [ih, lie_smul, smul_lie]

/-- Evaluating any Lie context on an element of a Lie ideal remains in that Lie ideal. -/
theorem evalCtx_mem_lieIdeal {R : Type*} [CommRing R] {X : Type*}
    {I : LieIdeal R (FreeLieAlgebra R X)} (ctx : List (Bool × FreeMagma X))
    {s : FreeLieAlgebra R X} (hs : s ∈ I) : evalCtx R ctx s ∈ I := by
  induction ctx with
  | nil => exact hs
  | cons p _ ih =>
    rcases p with ⟨dir, _⟩; cases dir
    · rw [evalCtx_cons_false]; exact I.lie_mem ih
    · rw [evalCtx_cons_true, ← lie_skew]; exact I.neg_mem (I.lie_mem ih)

/-- Evaluating any Lie context on an element `s ∈ S` lies in `LieSubmodule.lieSpan R _ S`. -/
@[simp] theorem evalCtx_mem_lieSpan {R : Type*} [CommRing R] {X : Type*}
    {S : Set (FreeLieAlgebra R X)} (ctx : List (Bool × FreeMagma X))
    {s : FreeLieAlgebra R X} (hs : s ∈ S) :
    evalCtx R ctx s ∈ LieSubmodule.lieSpan R (FreeLieAlgebra R X) S :=
  evalCtx_mem_lieIdeal ctx (LieSubmodule.subset_lieSpan hs)

end Contexts

section DegLexDefs

open scoped FreeMonoid.DegLex

/-- Shirshov's special normal `S`-word `[a s b]_{\bar s}` obtained by plugging `s` into the
special bracketing context
`FreeMonoid.shirshovSpecialCtx a ((toMonoidAlgebra R s).leadingWord hs) b`. -/
noncomputable def specialNormalWord (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (s : FreeLieAlgebra R X) (hs : toMonoidAlgebra R s ≠ 0) (a b : FreeMonoid X) :
    FreeLieAlgebra R X :=
  evalCtx R (FreeMonoid.shirshovSpecialCtx a ((toMonoidAlgebra R s).leadingWord hs) b) s

lemma specialNormalWord_def (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (s : FreeLieAlgebra R X) (hs : toMonoidAlgebra R s ≠ 0) (a b : FreeMonoid X) :
    specialNormalWord R s hs a b =
      evalCtx R (FreeMonoid.shirshovSpecialCtx a ((toMonoidAlgebra R s).leadingWord hs) b) s :=
  rfl

/-- Every special normal `S`-word lies in the Lie ideal generated by `S`. -/
@[simp] theorem specialNormalWord_mem_lieSpan {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {S : Set (FreeLieAlgebra R X)} {s : FreeLieAlgebra R X} (hs : toMonoidAlgebra R s ≠ 0)
    (hsS : s ∈ S) (a b : FreeMonoid X) :
    specialNormalWord R s hs a b ∈ LieSubmodule.lieSpan R (FreeLieAlgebra R X) S :=
  evalCtx_mem_lieSpan _ hsS

private lemma shirshovSpecialCtx_one_one {X : Type*} [LinearOrder X] {u : FreeMonoid X}
    (_hu : u ≠ 1) : FreeMonoid.shirshovSpecialCtx 1 u 1 = [] := by
  rw [FreeMonoid.shirshovSpecialCtx_def]
  have h1 : (1 * u * 1 : FreeMonoid X) = u := by simp
  split_ifs with h0
  · rfl
  · simp only [h1, FreeMonoid.toList_one, List.length_nil]
    set t := FreeMonoid.stdBracket u (by simpa [h1] using h0)
    have ht_yield : t.yield = u := FreeMonoid.yield_stdBracket _
    have hloc : FreeMonoid.locateMinimalCtx t 0 u.toList.length = ([], 1) := by
      cases ht : t with
      | of _ => rfl
      | mul l r =>
        have hl_pos := l.yield_length_pos; have hr_pos := r.yield_length_pos
        have hlen : u.toList.length = l.yield.toList.length + r.yield.toList.length := by
          rw [← ht_yield, ht, show (FreeMagma.mul l r).yield = l.yield * r.yield from
            FreeMagma.yield_mul l r, FreeMonoid.toList_mul, List.length_append]
        have h1' : ¬ 0 + u.toList.length ≤ l.yield.toList.length := by omega
        have h2' : ¬ l.yield.toList.length ≤ 0 := by omega
        have hloc_def : FreeMonoid.locateMinimalCtx (FreeMagma.mul l r) 0 u.toList.length =
            if 0 + u.toList.length ≤ l.yield.toList.length then
              let res := FreeMonoid.locateMinimalCtx l 0 u.toList.length
              ((true, r) :: res.1, res.2)
            else if l.yield.toList.length ≤ 0 then
              let res := FreeMonoid.locateMinimalCtx r (0 - l.yield.toList.length) u.toList.length
              ((false, l) :: res.1, res.2)
            else ([], FreeMonoid.ofList ((l * r).yield.toList.drop (0 + u.toList.length))) := rfl
        rw [hloc_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1' h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (h2' h))]
        exact Prod.ext rfl (FreeMonoid.ext (by simp [ht, ← ht_yield]))
    rw [hloc, FreeMonoid.cflFactor_one]; rfl

/-- Trivial flanking words `(1, 1)` recover `s` itself from `specialNormalWord R s hs 1 1`. -/
@[simp] theorem specialNormalWord_one_one {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    (s : FreeLieAlgebra R X) (hs : toMonoidAlgebra R s ≠ 0) :
    specialNormalWord R s hs 1 1 = s := by
  rw [specialNormalWord_def, shirshovSpecialCtx_one_one
    (isALSW_leadingWord_toMonoidAlgebra (fun h0 ↦ hs (by rw [h0, map_zero])) hs).ne_one,
    evalCtx_nil]

private lemma isNLSW_three_of_gt_gt {X : Type*} [LinearOrder X] {x y z : X}
    (hxy : y < x) (hyz : z < y) :
    (FreeMagma.of x * (FreeMagma.of y * FreeMagma.of z)).IsNLSW := by
  have hyz_al : FreeMonoid.IsALSW (FreeMonoid.of y * FreeMonoid.of z) :=
    FreeMonoid.isALSW_mul_of_lt (FreeMonoid.isALSW_of y) (FreeMonoid.isALSW_of z) (by
      simpa only [mul_one] using
        FreeMonoid.toShirshovLex_of_mul_lt_of_mul_iff (u := 1) (v := 1).mpr (Or.inl hyz))
  have hxyz_al : FreeMonoid.IsALSW (FreeMonoid.of x * (FreeMagma.of y * FreeMagma.of z).yield) :=
    FreeMonoid.isALSW_mul_of_lt (FreeMonoid.isALSW_of x) hyz_al (by
      rw [FreeMagma.yield_mul, FreeMagma.yield_of, FreeMagma.yield_of]
      simpa only [mul_one] using FreeMonoid.toShirshovLex_of_mul_lt_of_mul_iff
        (u := FreeMonoid.of z) (v := 1).mpr (Or.inl hxy))
  exact (FreeMagma.isNLSW_mul_of x (FreeMagma.of y * FreeMagma.of z)).mpr
    ⟨hxyz_al, (FreeMagma.isNLSW_mul_of y (FreeMagma.of z)).mpr ⟨hyz_al, FreeMagma.isNLSW_of z⟩⟩

private lemma stdBracket_three_of_gt_gt {X : Type*} [LinearOrder X] {x y z : X}
    (hxy : y < x) (hyz : z < y) (hne : FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z ≠ 1) :
    FreeMonoid.stdBracket (FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z) hne =
      FreeMagma.of x * (FreeMagma.of y * FreeMagma.of z) := by
  have ht := isNLSW_three_of_gt_gt hxy hyz
  have heq := (FreeMonoid.eq_stdBracket_of_isNLSW ht).symm
  clear ht; generalize_proofs at heq
  simpa only [FreeMagma.yield_mul, FreeMagma.yield_of, mul_assoc] using heq

/-- Three-letter right-extension special normal word for `x > y > z`:
`specialNormalWord R f hf 1 (FreeMonoid.of z) = ⁅f, FreeLieAlgebra.of R z⁆` when
`(toMonoidAlgebra R f).leadingWord hf = FreeMonoid.of x * FreeMonoid.of y`. -/
theorem specialNormalWord_one_of_gt_gt (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    {x y z : X} (hxy : y < x) (hyz : z < y) (f : FreeLieAlgebra R X)
    (hf : toMonoidAlgebra R f ≠ 0)
    (hlw : (toMonoidAlgebra R f).leadingWord hf = FreeMonoid.of x * FreeMonoid.of y) :
    specialNormalWord R f hf 1 (FreeMonoid.of z) = ⁅f, FreeLieAlgebra.of R z⁆ := by
  rw [specialNormalWord_def, hlw, FreeMonoid.shirshovSpecialCtx_def]
  have hne : (1 * (FreeMonoid.of x * FreeMonoid.of y) * FreeMonoid.of z : FreeMonoid X) ≠ 1 := by
    simp [mul_assoc]
  split_ifs with h0
  · exact False.elim (hne h0)
  · simp only [FreeMonoid.toList_one, List.length_nil, FreeMonoid.toList_mul,
      FreeMonoid.toList_of, one_mul]
    rw [stdBracket_three_of_gt_gt hxy hyz]
    have hloc : FreeMonoid.locateMinimalCtx (FreeMagma.of x * (FreeMagma.of y * FreeMagma.of z))
        0 ([x] ++ [y]).length = ([], FreeMonoid.of z) := by
      have h1 : ¬ 0 + ([x] ++ [y]).length ≤ (FreeMagma.of x).yield.toList.length := by simp
      have h2 : ¬ (FreeMagma.of x).yield.toList.length ≤ 0 := by simp
      have hloc_def : FreeMonoid.locateMinimalCtx
          (FreeMagma.of x * (FreeMagma.of y * FreeMagma.of z)) 0 ([x] ++ [y]).length =
          if 0 + ([x] ++ [y]).length ≤ (FreeMagma.of x).yield.toList.length then
            let res := FreeMonoid.locateMinimalCtx (FreeMagma.of x) 0 ([x] ++ [y]).length
            ((true, FreeMagma.of y * FreeMagma.of z) :: res.1, res.2)
          else if (FreeMagma.of x).yield.toList.length ≤ 0 then
            let res := FreeMonoid.locateMinimalCtx (FreeMagma.of y * FreeMagma.of z)
              (0 - (FreeMagma.of x).yield.toList.length) ([x] ++ [y]).length
            ((false, FreeMagma.of x) :: res.1, res.2)
          else ([], FreeMonoid.ofList
            ((FreeMagma.of x * (FreeMagma.of y * FreeMagma.of z)).yield.toList.drop
              (0 + ([x] ++ [y]).length))) := rfl
      rw [hloc_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h))]
      exact Prod.ext rfl (FreeMonoid.ext (by simp))
    have hcfl : FreeMonoid.cflFactor (FreeMonoid.of z) = [FreeMonoid.of z] :=
      (FreeMonoid.cflFactor_unique (fun c hc ↦ (List.mem_singleton.mp hc) ▸ FreeMonoid.isALSW_of z)
        (List.isChain_singleton _) (by simp)).symm
    have hcfl_aux : FreeMonoid.cflCtxAux [FreeMonoid.of z] = [(true, FreeMagma.of z)] := by
      change (if hc : FreeMonoid.of z = 1 then FreeMonoid.cflCtxAux []
        else FreeMonoid.cflCtxAux [] ++
          [(true, FreeMonoid.stdBracket (FreeMonoid.of z) hc)]) = _
      split_ifs with hz
      · exact False.elim (FreeMonoid.of_ne_one z hz)
      · rfl
    rw [hloc, hcfl, hcfl_aux]
    simp [evalCtx_cons_true, evalCtx_nil]

/-- Three-letter left-extension special normal word for `x > y > z`:
`specialNormalWord R g hg (FreeMonoid.of x) 1 = ⁅FreeLieAlgebra.of R x, g⁆` when
`(toMonoidAlgebra R g).leadingWord hg = FreeMonoid.of y * FreeMonoid.of z`. -/
theorem specialNormalWord_of_one_gt_gt (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    {x y z : X} (hxy : y < x) (hyz : z < y) (g : FreeLieAlgebra R X)
    (hg : toMonoidAlgebra R g ≠ 0)
    (hlw : (toMonoidAlgebra R g).leadingWord hg = FreeMonoid.of y * FreeMonoid.of z) :
    specialNormalWord R g hg (FreeMonoid.of x) 1 = ⁅FreeLieAlgebra.of R x, g⁆ := by
  rw [specialNormalWord_def, hlw, FreeMonoid.shirshovSpecialCtx_def]
  have hne : (FreeMonoid.of x * (FreeMonoid.of y * FreeMonoid.of z) * 1 : FreeMonoid X) ≠ 1 := by
    simp
  split_ifs with h0
  · exact False.elim (hne h0)
  · simp only [FreeMonoid.toList_of, List.length_singleton, FreeMonoid.toList_mul, mul_one,
      ← mul_assoc]
    rw [stdBracket_three_of_gt_gt hxy hyz]
    have hloc2 : FreeMonoid.locateMinimalCtx (FreeMagma.of y * FreeMagma.of z)
        (1 - (FreeMagma.of x).yield.toList.length) ([y] ++ [z]).length = ([], 1) := by
      have h3 : ¬ (1 - (FreeMagma.of x).yield.toList.length + ([y] ++ [z]).length ≤
          (FreeMagma.of y).yield.toList.length) := by simp
      have h4 : ¬ (FreeMagma.of y).yield.toList.length ≤
          1 - (FreeMagma.of x).yield.toList.length := by simp
      have hdef2 : FreeMonoid.locateMinimalCtx (FreeMagma.of y * FreeMagma.of z)
          (1 - (FreeMagma.of x).yield.toList.length) ([y] ++ [z]).length =
          if 1 - (FreeMagma.of x).yield.toList.length + ([y] ++ [z]).length ≤
              (FreeMagma.of y).yield.toList.length then
            let res := FreeMonoid.locateMinimalCtx (FreeMagma.of y)
              (1 - (FreeMagma.of x).yield.toList.length) ([y] ++ [z]).length
            ((true, FreeMagma.of z) :: res.1, res.2)
          else if (FreeMagma.of y).yield.toList.length ≤
              1 - (FreeMagma.of x).yield.toList.length then
            let res := FreeMonoid.locateMinimalCtx (FreeMagma.of z)
              (1 - (FreeMagma.of x).yield.toList.length - (FreeMagma.of y).yield.toList.length)
              ([y] ++ [z]).length
            ((false, FreeMagma.of y) :: res.1, res.2)
          else ([], FreeMonoid.ofList ((FreeMagma.of y * FreeMagma.of z).yield.toList.drop
            (1 - (FreeMagma.of x).yield.toList.length + ([y] ++ [z]).length))) := rfl
      rw [hdef2, ite_eq_right_iff.mpr (fun h ↦ False.elim (h3 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (h4 h))]
      exact Prod.ext rfl (FreeMonoid.ext (by simp))
    have hloc1 : FreeMonoid.locateMinimalCtx (FreeMagma.of x * (FreeMagma.of y * FreeMagma.of z))
        1 ([y] ++ [z]).length = ([(false, FreeMagma.of x)], 1) := by
      have h1 : ¬ 1 + ([y] ++ [z]).length ≤ (FreeMagma.of x).yield.toList.length := by simp
      have h2 : (FreeMagma.of x).yield.toList.length ≤ 1 := by simp
      have hdef1 : FreeMonoid.locateMinimalCtx
          (FreeMagma.of x * (FreeMagma.of y * FreeMagma.of z)) 1 ([y] ++ [z]).length =
          if 1 + ([y] ++ [z]).length ≤ (FreeMagma.of x).yield.toList.length then
            let res := FreeMonoid.locateMinimalCtx (FreeMagma.of x) 1 ([y] ++ [z]).length
            ((true, FreeMagma.of y * FreeMagma.of z) :: res.1, res.2)
          else if (FreeMagma.of x).yield.toList.length ≤ 1 then
            let res := FreeMonoid.locateMinimalCtx (FreeMagma.of y * FreeMagma.of z)
              (1 - (FreeMagma.of x).yield.toList.length) ([y] ++ [z]).length
            ((false, FreeMagma.of x) :: res.1, res.2)
          else ([], FreeMonoid.ofList
            ((FreeMagma.of x * (FreeMagma.of y * FreeMagma.of z)).yield.toList.drop
              (1 + ([y] ++ [z]).length))) := rfl
      rw [hdef1, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
        ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h2)), hloc2]
    rw [hloc1, FreeMonoid.cflFactor_one, show FreeMonoid.cflCtxAux ([] : List (FreeMonoid X)) = []
      from rfl, List.append_nil, evalCtx_cons_false, evalCtx_nil, TauCeti.FreeLieAlgebra.word_of]

/-- A Lie context evaluation `evalCtx R ctx s` is a normal `S`-word if its associative image is
nonzero and has `DegLex` leading word `(ctxYield ctx).1 * \bar s * (ctxYield ctx).2`. -/
def IsNormalSWord (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (s : FreeLieAlgebra R X) (hs : toMonoidAlgebra R s ≠ 0)
    (ctx : List (Bool × FreeMagma X)) : Prop :=
  ∃ hne : toMonoidAlgebra R (evalCtx R ctx s) ≠ 0,
    (toMonoidAlgebra R (evalCtx R ctx s)).leadingWord hne =
      (FreeMonoid.ctxYield ctx).1 * (toMonoidAlgebra R s).leadingWord hs *
        (FreeMonoid.ctxYield ctx).2

lemma isNormalSWord_def (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (s : FreeLieAlgebra R X) (hs : toMonoidAlgebra R s ≠ 0) (ctx : List (Bool × FreeMagma X)) :
    IsNormalSWord R s hs ctx = (∃ hne : toMonoidAlgebra R (evalCtx R ctx s) ≠ 0,
      (toMonoidAlgebra R (evalCtx R ctx s)).leadingWord hne =
        (FreeMonoid.ctxYield ctx).1 * (toMonoidAlgebra R s).leadingWord hs *
          (FreeMonoid.ctxYield ctx).2) := rfl

@[grind =] lemma isNormalSWord_iff {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {s : FreeLieAlgebra R X} {hs : toMonoidAlgebra R s ≠ 0} {ctx : List (Bool × FreeMagma X)} :
    IsNormalSWord R s hs ctx ↔ ∃ hne : toMonoidAlgebra R (evalCtx R ctx s) ≠ 0,
      (toMonoidAlgebra R (evalCtx R ctx s)).leadingWord hne =
        (FreeMonoid.ctxYield ctx).1 * (toMonoidAlgebra R s).leadingWord hs *
          (FreeMonoid.ctxYield ctx).2 := Iff.rfl

/-- A subset `S ⊆ FreeLieAlgebra R X` is monic if `toMonoidAlgebra R s` is `DegLex`-monic for
every `s ∈ S`. -/
def IsLieMonicSet (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra R X)) : Prop :=
  ∀ s ∈ S, (toMonoidAlgebra R s).IsMonicPoly

lemma isLieMonicSet_def (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra R X)) :
    IsLieMonicSet R S = ∀ s ∈ S, (toMonoidAlgebra R s).IsMonicPoly := rfl

@[simp, grind =] lemma isLieMonicSet_iff {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {S : Set (FreeLieAlgebra R X)} :
    IsLieMonicSet R S ↔ ∀ s ∈ S, (toMonoidAlgebra R s).IsMonicPoly := Iff.rfl

lemma isLieMonicSet_empty (R : Type*) [CommRing R] {X : Type*} [LinearOrder X] :
    IsLieMonicSet R (∅ : Set (FreeLieAlgebra R X)) := fun _ h ↦ False.elim h

lemma IsLieMonicSet.mono {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {S T : Set (FreeLieAlgebra R X)} (hST : S ⊆ T) (hT : IsLieMonicSet R T) :
    IsLieMonicSet R S := fun s hs ↦ hT s (hST hs)

lemma IsLieMonicSet.image_toMonoidAlgebra {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {S : Set (FreeLieAlgebra R X)} (hS : IsLieMonicSet R S) :
    MonoidAlgebra.IsMonicSet (toMonoidAlgebra R '' S) := by
  rw [MonoidAlgebra.isMonicSet_iff]; rintro _ ⟨s, hs, rfl⟩; exact hS s hs

lemma IsLieMonicSet.toMonoidAlgebra_ne_zero {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {S : Set (FreeLieAlgebra R X)} (hS : IsLieMonicSet R S) {s : FreeLieAlgebra R X}
    (hs : s ∈ S) : toMonoidAlgebra R s ≠ 0 := (hS s hs).ne_zero

lemma IsLieMonicSet.ne_zero {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {S : Set (FreeLieAlgebra R X)} (hS : IsLieMonicSet R S) {s : FreeLieAlgebra R X}
    (hs : s ∈ S) : s ≠ 0 := fun h0 ↦ (hS.toMonoidAlgebra_ne_zero hs) (by rw [h0, map_zero])

/-- Lie intersection composition `(f, g)_w = [f b]_{\bar f} - [a g]_{\bar g}` for overlapping
leading words `w = \bar f b = a \bar g`. -/
noncomputable def lieIntersectionComp (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (f : FreeLieAlgebra R X) (hf : toMonoidAlgebra R f ≠ 0)
    (g : FreeLieAlgebra R X) (hg : toMonoidAlgebra R g ≠ 0)
    (a b : FreeMonoid X) : FreeLieAlgebra R X :=
  specialNormalWord R f hf 1 b - specialNormalWord R g hg a 1

lemma lieIntersectionComp_def (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (f : FreeLieAlgebra R X) (hf : toMonoidAlgebra R f ≠ 0)
    (g : FreeLieAlgebra R X) (hg : toMonoidAlgebra R g ≠ 0) (a b : FreeMonoid X) :
    lieIntersectionComp R f hf g hg a b =
      specialNormalWord R f hf 1 b - specialNormalWord R g hg a 1 := rfl

theorem lieIntersectionComp_mem_lieSpan {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {S : Set (FreeLieAlgebra R X)} {f g : FreeLieAlgebra R X}
    (hf : toMonoidAlgebra R f ≠ 0) (hfS : f ∈ S)
    (hg : toMonoidAlgebra R g ≠ 0) (hgS : g ∈ S) (a b : FreeMonoid X) :
    lieIntersectionComp R f hf g hg a b ∈ LieSubmodule.lieSpan R (FreeLieAlgebra R X) S :=
  sub_mem (specialNormalWord_mem_lieSpan hf hfS 1 b) (specialNormalWord_mem_lieSpan hg hgS a 1)

/-- Lie inclusion composition `(f, g)_w = f - [a g b]_{\bar g}` for nested leading words
`w = \bar f = a \bar g b`. -/
noncomputable def lieInclusionComp (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (f g : FreeLieAlgebra R X) (hg : toMonoidAlgebra R g ≠ 0)
    (a b : FreeMonoid X) : FreeLieAlgebra R X :=
  f - specialNormalWord R g hg a b

lemma lieInclusionComp_def (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (f g : FreeLieAlgebra R X) (hg : toMonoidAlgebra R g ≠ 0) (a b : FreeMonoid X) :
    lieInclusionComp R f g hg a b = f - specialNormalWord R g hg a b := rfl

theorem lieInclusionComp_mem_lieSpan {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {S : Set (FreeLieAlgebra R X)} {f g : FreeLieAlgebra R X} (hfS : f ∈ S)
    (hg : toMonoidAlgebra R g ≠ 0) (hgS : g ∈ S) (a b : FreeMonoid X) :
    lieInclusionComp R f g hg a b ∈ LieSubmodule.lieSpan R (FreeLieAlgebra R X) S :=
  sub_mem (LieSubmodule.subset_lieSpan hfS) (specialNormalWord_mem_lieSpan hg hgS a b)

/-- The `(S, w)`-bounded `R`-submodule of `FreeLieAlgebra R X` spanned by all normal `S`-words
`evalCtx R ctx s` whose leading word `(ctxYield ctx).1 * \bar s * (ctxYield ctx).2 < w` in
`FreeMonoid.DegLex`. -/
noncomputable def lieTrivialMod (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra R X)) (w : FreeMonoid X) :
    Submodule R (FreeLieAlgebra R X) :=
  Submodule.span R { p | ∃ s ∈ S, ∃ hs : toMonoidAlgebra R s ≠ 0,
    ∃ ctx : List (Bool × FreeMagma X), IsNormalSWord R s hs ctx ∧
      (FreeMonoid.ctxYield ctx).1 * (toMonoidAlgebra R s).leadingWord hs *
        (FreeMonoid.ctxYield ctx).2 < w ∧ p = evalCtx R ctx s }

lemma lieTrivialMod_def (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra R X)) (w : FreeMonoid X) :
    lieTrivialMod R S w = Submodule.span R { p | ∃ s ∈ S, ∃ hs : toMonoidAlgebra R s ≠ 0,
      ∃ ctx : List (Bool × FreeMagma X), IsNormalSWord R s hs ctx ∧
        (FreeMonoid.ctxYield ctx).1 * (toMonoidAlgebra R s).leadingWord hs *
          (FreeMonoid.ctxYield ctx).2 < w ∧ p = evalCtx R ctx s } := rfl

lemma evalCtx_mem_lieTrivialMod_of_lt {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {S : Set (FreeLieAlgebra R X)} {s : FreeLieAlgebra R X} (hsS : s ∈ S)
    (hs : toMonoidAlgebra R s ≠ 0) {ctx : List (Bool × FreeMagma X)}
    (hnorm : IsNormalSWord R s hs ctx) {w : FreeMonoid X}
    (hlt : (FreeMonoid.ctxYield ctx).1 * (toMonoidAlgebra R s).leadingWord hs *
      (FreeMonoid.ctxYield ctx).2 < w) :
    evalCtx R ctx s ∈ lieTrivialMod R S w :=
  Submodule.subset_span ⟨s, hsS, hs, ctx, hnorm, hlt, rfl⟩

lemma lieTrivialMod_mono {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {S₁ S₂ : Set (FreeLieAlgebra R X)} (hS : S₁ ⊆ S₂) {w₁ w₂ : FreeMonoid X} (hw : w₁ ≤ w₂) :
    lieTrivialMod R S₁ w₁ ≤ lieTrivialMod R S₂ w₂ :=
  Submodule.span_mono fun _ ⟨s, hsS, hs, ctx, hnorm, hlt, hp⟩ ↦
    ⟨s, hS hsS, hs, ctx, hnorm, hlt.trans_le hw, hp⟩

/-- Every element of `lieTrivialMod R S w` belongs to `LieSubmodule.lieSpan R _ S`. -/
theorem lieTrivialMod_le_lieSpan {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra R X)) (w : FreeMonoid X) :
    lieTrivialMod R S w ≤ (LieSubmodule.lieSpan R (FreeLieAlgebra R X) S : Submodule R _) := by
  rw [lieTrivialMod_def, Submodule.span_le]
  rintro _ ⟨s, hsS, _, ctx, _, _, rfl⟩; exact evalCtx_mem_lieSpan ctx hsS

@[elab_as_elim]
lemma lieTrivialMod_induction {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {S : Set (FreeLieAlgebra R X)} {w : FreeMonoid X} {motive : FreeLieAlgebra R X → Prop}
    (gen : ∀ s ∈ S, ∀ (hs : toMonoidAlgebra R s ≠ 0) (ctx : List (Bool × FreeMagma X)),
      IsNormalSWord R s hs ctx →
      (FreeMonoid.ctxYield ctx).1 * (toMonoidAlgebra R s).leadingWord hs *
        (FreeMonoid.ctxYield ctx).2 < w → motive (evalCtx R ctx s))
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : R) x, motive x → motive (c • x))
    {p : FreeLieAlgebra R X} (hp : p ∈ lieTrivialMod R S w) : motive p :=
  Submodule.span_induction
    (by rintro _ ⟨s, hsS, hs, ctx, hnorm, hlt, rfl⟩; exact gen s hsS hs ctx hnorm hlt)
    zero (fun x y _ _ hx hy ↦ add x y hx hy) (fun c x _ hx ↦ smul c x hx) hp

/-- Triviality of a Lie polynomial modulo `(S, w)`: `h ∈ lieTrivialMod R S w`. -/
def IsLieTrivialMod (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra R X)) (w : FreeMonoid X) (h : FreeLieAlgebra R X) : Prop :=
  h ∈ lieTrivialMod R S w

lemma isLieTrivialMod_def (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra R X)) (w : FreeMonoid X) (h : FreeLieAlgebra R X) :
    IsLieTrivialMod R S w h = (h ∈ lieTrivialMod R S w) := rfl

@[grind =] lemma isLieTrivialMod_iff {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {S : Set (FreeLieAlgebra R X)} {w : FreeMonoid X} {h : FreeLieAlgebra R X} :
    IsLieTrivialMod R S w h ↔ h ∈ lieTrivialMod R S w := Iff.rfl

/-- A monic subset `S ⊆ FreeLieAlgebra R X` is a Lie Gröbner–Shirshov basis if every intersection
composition (along nonempty overlaps `a, b ≠ 1`) and every inclusion composition of elements in `S`
is Lie trivial modulo `(S, w)`. -/
def IsLieGrobnerShirshovBasis (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra R X)) : Prop :=
  IsLieMonicSet R S ∧
    (∀ f ∈ S, ∀ hf : toMonoidAlgebra R f ≠ 0, ∀ g ∈ S, ∀ hg : toMonoidAlgebra R g ≠ 0,
      ∀ w a b : FreeMonoid X, a ≠ 1 → b ≠ 1 →
        w = (toMonoidAlgebra R f).leadingWord hf * b →
        w = a * (toMonoidAlgebra R g).leadingWord hg →
        w.toList.length < ((toMonoidAlgebra R f).leadingWord hf).toList.length +
          ((toMonoidAlgebra R g).leadingWord hg).toList.length →
        IsLieTrivialMod R S w (lieIntersectionComp R f hf g hg a b)) ∧
    (∀ f ∈ S, ∀ hf : toMonoidAlgebra R f ≠ 0, ∀ g ∈ S, ∀ hg : toMonoidAlgebra R g ≠ 0,
      ∀ w a b : FreeMonoid X,
        w = (toMonoidAlgebra R f).leadingWord hf →
        w = a * (toMonoidAlgebra R g).leadingWord hg * b →
        IsLieTrivialMod R S w (lieInclusionComp R f g hg a b))

lemma isLieGrobnerShirshovBasis_def (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra R X)) :
    IsLieGrobnerShirshovBasis R S = (IsLieMonicSet R S ∧
      (∀ f ∈ S, ∀ hf : toMonoidAlgebra R f ≠ 0, ∀ g ∈ S, ∀ hg : toMonoidAlgebra R g ≠ 0,
        ∀ w a b : FreeMonoid X, a ≠ 1 → b ≠ 1 →
          w = (toMonoidAlgebra R f).leadingWord hf * b →
          w = a * (toMonoidAlgebra R g).leadingWord hg →
          w.toList.length < ((toMonoidAlgebra R f).leadingWord hf).toList.length +
            ((toMonoidAlgebra R g).leadingWord hg).toList.length →
          IsLieTrivialMod R S w (lieIntersectionComp R f hf g hg a b)) ∧
      (∀ f ∈ S, ∀ hf : toMonoidAlgebra R f ≠ 0, ∀ g ∈ S, ∀ hg : toMonoidAlgebra R g ≠ 0,
        ∀ w a b : FreeMonoid X,
          w = (toMonoidAlgebra R f).leadingWord hf →
          w = a * (toMonoidAlgebra R g).leadingWord hg * b →
          IsLieTrivialMod R S w (lieInclusionComp R f g hg a b))) := rfl

@[grind =] lemma isLieGrobnerShirshovBasis_iff {R : Type*} [CommRing R] {X : Type*}
    [LinearOrder X] {S : Set (FreeLieAlgebra R X)} :
    IsLieGrobnerShirshovBasis R S ↔ IsLieMonicSet R S ∧
      (∀ f ∈ S, ∀ hf : toMonoidAlgebra R f ≠ 0, ∀ g ∈ S, ∀ hg : toMonoidAlgebra R g ≠ 0,
        ∀ w a b : FreeMonoid X, a ≠ 1 → b ≠ 1 →
          w = (toMonoidAlgebra R f).leadingWord hf * b →
          w = a * (toMonoidAlgebra R g).leadingWord hg →
          w.toList.length < ((toMonoidAlgebra R f).leadingWord hf).toList.length +
            ((toMonoidAlgebra R g).leadingWord hg).toList.length →
          IsLieTrivialMod R S w (lieIntersectionComp R f hf g hg a b)) ∧
      (∀ f ∈ S, ∀ hf : toMonoidAlgebra R f ≠ 0, ∀ g ∈ S, ∀ hg : toMonoidAlgebra R g ≠ 0,
        ∀ w a b : FreeMonoid X,
          w = (toMonoidAlgebra R f).leadingWord hf →
          w = a * (toMonoidAlgebra R g).leadingWord hg * b →
          IsLieTrivialMod R S w (lieInclusionComp R f g hg a b)) := Iff.rfl

lemma IsLieGrobnerShirshovBasis.isLieMonicSet {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {S : Set (FreeLieAlgebra R X)} (h : IsLieGrobnerShirshovBasis R S) :
    IsLieMonicSet R S := h.1

lemma IsLieGrobnerShirshovBasis.intersection_trivial {R : Type*} [CommRing R] {X : Type*}
    [LinearOrder X] {S : Set (FreeLieAlgebra R X)} (h : IsLieGrobnerShirshovBasis R S)
    {f : FreeLieAlgebra R X} (hfS : f ∈ S) (hf : toMonoidAlgebra R f ≠ 0)
    {g : FreeLieAlgebra R X} (hgS : g ∈ S) (hg : toMonoidAlgebra R g ≠ 0)
    {w a b : FreeMonoid X} (ha : a ≠ 1) (hb : b ≠ 1)
    (hw₁ : w = (toMonoidAlgebra R f).leadingWord hf * b)
    (hw₂ : w = a * (toMonoidAlgebra R g).leadingWord hg)
    (hlen : w.toList.length < ((toMonoidAlgebra R f).leadingWord hf).toList.length +
      ((toMonoidAlgebra R g).leadingWord hg).toList.length) :
    IsLieTrivialMod R S w (lieIntersectionComp R f hf g hg a b) :=
  h.2.1 f hfS hf g hgS hg w a b ha hb hw₁ hw₂ hlen

lemma IsLieGrobnerShirshovBasis.inclusion_trivial {R : Type*} [CommRing R] {X : Type*}
    [LinearOrder X] {S : Set (FreeLieAlgebra R X)} (h : IsLieGrobnerShirshovBasis R S)
    {f : FreeLieAlgebra R X} (hfS : f ∈ S) (hf : toMonoidAlgebra R f ≠ 0)
    {g : FreeLieAlgebra R X} (hgS : g ∈ S) (hg : toMonoidAlgebra R g ≠ 0)
    {w a b : FreeMonoid X} (hw₁ : w = (toMonoidAlgebra R f).leadingWord hf)
    (hw₂ : w = a * (toMonoidAlgebra R g).leadingWord hg * b) :
    IsLieTrivialMod R S w (lieInclusionComp R f g hg a b) :=
  h.2.2 f hfS hf g hgS hg w a b hw₁ hw₂

/-- Intersection triviality allowing arbitrary `a, b : FreeMonoid X` (delegating `a = 1` or `b = 1`
to inclusion triviality). -/
theorem IsLieGrobnerShirshovBasis.intersection_trivial_of_freeMonoid {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] {S : Set (FreeLieAlgebra R X)} (h : IsLieGrobnerShirshovBasis R S)
    {f : FreeLieAlgebra R X} (hfS : f ∈ S) (hf : toMonoidAlgebra R f ≠ 0)
    {g : FreeLieAlgebra R X} (hgS : g ∈ S) (hg : toMonoidAlgebra R g ≠ 0)
    {w a b : FreeMonoid X} (hw₁ : w = (toMonoidAlgebra R f).leadingWord hf * b)
    (hw₂ : w = a * (toMonoidAlgebra R g).leadingWord hg)
    (hlen : w.toList.length < ((toMonoidAlgebra R f).leadingWord hf).toList.length +
      ((toMonoidAlgebra R g).leadingWord hg).toList.length) :
    IsLieTrivialMod R S w (lieIntersectionComp R f hf g hg a b) := by
  by_cases ha : a = 1
  · subst ha
    have hinc := h.inclusion_trivial hgS hg hfS hf (w := w) (a := 1) (b := b)
      (by simpa using hw₂) (by simpa using hw₁)
    rw [isLieTrivialMod_iff, show lieIntersectionComp R f hf g hg 1 b =
        -lieInclusionComp R g f hf 1 b by
      simp only [lieIntersectionComp_def, lieInclusionComp_def, specialNormalWord_one_one]; abel]
    exact neg_mem hinc
  · by_cases hb : b = 1
    · subst hb
      simpa only [lieIntersectionComp_def, lieInclusionComp_def, specialNormalWord_one_one] using
        h.inclusion_trivial hfS hf hgS hg (w := w) (a := a) (b := 1)
          (by simpa using hw₁) (by simpa using hw₂)
    · exact h.intersection_trivial hfS hf hgS hg ha hb hw₁ hw₂ hlen

/-- Index subtype of `S`-irreducible associative Lyndon–Shirshov words. -/
def lieIrrIdx (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra R X)) : Type _ :=
  { u : FreeMonoid X //
    FreeMonoid.IsALSW u ∧ u ∈ MonoidAlgebra.shirshovIrreducibles (toMonoidAlgebra R '' S) }

lemma lieIrrIdx_def (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra R X)) :
    lieIrrIdx R S = { u : FreeMonoid X //
      FreeMonoid.IsALSW u ∧ u ∈ MonoidAlgebra.shirshovIrreducibles (toMonoidAlgebra R '' S) } :=
  rfl

lemma mem_shirshovIrreducibles_image_toMonoidAlgebra_iff {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] {S : Set (FreeLieAlgebra R X)} {u : FreeMonoid X} :
    u ∈ MonoidAlgebra.shirshovIrreducibles (toMonoidAlgebra R '' S) ↔
      ∀ s ∈ S, ∀ hs : toMonoidAlgebra R s ≠ 0, ∀ a b : FreeMonoid X,
        u ≠ a * (toMonoidAlgebra R s).leadingWord hs * b := by
  rw [MonoidAlgebra.mem_shirshovIrreducibles_iff]
  exact ⟨fun h s hsS hs a b ↦ h _ ⟨s, hsS, rfl⟩ hs a b,
    fun h _ ⟨s, hsS, hse⟩ hs a b ↦ hse ▸ h s hsS (hse ▸ hs) a b⟩

/-- The `S`-irreducible non-associative Lyndon–Shirshov basis element `[u]_{\mathrm{Lie}}` for
`u : lieIrrIdx R S`. -/
noncomputable def lieIrrElem (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra R X)) (u : lieIrrIdx R S) : FreeLieAlgebra R X :=
  lyndonShirshovWord R u.val u.property.1.ne_one

lemma lieIrrElem_def (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra R X)) (u : lieIrrIdx R S) :
    lieIrrElem R S u = lyndonShirshovWord R u.val u.property.1.ne_one := rfl

/-- The set `Irr(S) ⊆ FreeLieAlgebra R X` of `S`-irreducible Lyndon–Shirshov Lie words. -/
noncomputable def lieIrrSet (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra R X)) : Set (FreeLieAlgebra R X) :=
  Set.range (lieIrrElem R S)

lemma lieIrrSet_def (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra R X)) :
    lieIrrSet R S = Set.range (lieIrrElem R S) := rfl

@[simp, grind =] lemma mem_lieIrrSet_iff {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {S : Set (FreeLieAlgebra R X)} {f : FreeLieAlgebra R X} :
    f ∈ lieIrrSet R S ↔
      ∃ (u : FreeMonoid X) (hu : FreeMonoid.IsALSW u),
        u ∈ MonoidAlgebra.shirshovIrreducibles (toMonoidAlgebra R '' S) ∧
          f = lyndonShirshovWord R u hu.ne_one := by
  rw [lieIrrSet_def, Set.mem_range]
  constructor
  · rintro ⟨⟨u, hu, hirr⟩, rfl⟩; exact ⟨u, hu, hirr, rfl⟩
  · rintro ⟨u, hu, hirr, rfl⟩; exact ⟨⟨u, hu, hirr⟩, rfl⟩

lemma lieIrrElem_mem_lieIrrSet (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (S : Set (FreeLieAlgebra R X)) (u : lieIrrIdx R S) :
    lieIrrElem R S u ∈ lieIrrSet R S := ⟨u, rfl⟩

lemma lieIrrSet_antitone {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {S₁ S₂ : Set (FreeLieAlgebra R X)} (hS : S₁ ⊆ S₂) :
    lieIrrSet R S₂ ⊆ lieIrrSet R S₁ := by
  intro f hf; rw [mem_lieIrrSet_iff] at hf ⊢
  rcases hf with ⟨u, hu, hirr, rfl⟩
  exact ⟨u, hu, MonoidAlgebra.shirshovIrreducibles_antitone (Set.image_mono hS) hirr, rfl⟩

@[simp] lemma lieIrrSet_empty (R : Type*) [CommRing R] {X : Type*} [LinearOrder X] :
    lieIrrSet R (∅ : Set (FreeLieAlgebra R X)) =
      Set.range fun w : {w : FreeMonoid X // FreeMonoid.IsALSW w} ↦
        lyndonShirshovWord R w.val w.property.ne_one := by
  ext f; simp [mem_lieIrrSet_iff, eq_comm]

end DegLexDefs

end FreeLieAlgebra

end

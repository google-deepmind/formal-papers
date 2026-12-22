module

public import PaperLib.Combinatorics.SignedPermutation.FlagMajorIndex
public import PaperLib.Combinatorics.SignedPermutation.Coxeter
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean Reflection Representation and Type-$B_n$ Root System of Signed Permutations

This module constructs the faithful orthogonal Euclidean representation, type-$B_n$ root system,
root-inversion length function (shown equal to `SignedPerm.invCount`), simple-root step law,
exchange condition, and semidirect/flag factorizations for the canonical Coxeter generators
(`SignedPerm.signFlip := SignedPerm.flipGen`, `SignedPerm.adjTransp := SignedPerm.swapGen`,
`SignedPerm.simpleGen := SignedPerm.coxeterSimpleRev`,
`SignedPerm.longestElem := SignedPerm.longestElement`) of the hyperoctahedral group `SignedPerm n`
($B_n \cong C_2 \wr S_n$).

## Main declarations

- `SignedPerm.signFlip`, `SignedPerm.signProd`,
  `SignedPerm.self_eq_permEmbedHom_mul_signProd`, `SignedPerm.eq_permEmbedHom_mul_signProd_iff`:
  coordinate sign-flips $t_k$, sign-products, and unique semidirect factorization
  $w = \iota(\beta) \prod_k t_k^{r_k}$ via `SignedPerm.permEmbedHom`.
- `SignedPerm.adjTransp`, `SignedPerm.simpleGen`, `SignedPerm.simpleGenerators`,
  `SignedPerm.closure_simpleGenerators`, `SignedPerm.flagGen_eq_listProd`: adjacent transpositions
  $s_i$, simple Coxeter generators $S = \{t_0, s_0, \dots, s_{n-2}\}$, generation of $B_n$, and
  factorization of the Adin–Roichman flag generators $\sigma_i = s_{i-1} \cdots s_0 t_0$.
- `SignedPerm.longestElem`, `SignedPerm.longestElem_mem_center`: central longest element
  $w_0 = t_0 \cdots t_{n-1}$ of $B_n$.
- `SignedPerm.stdBasis`, `SignedPerm.toEuclideanLin`, `SignedPerm.rhoVec`,
  `SignedPerm.toEuclideanLin_injective`, `SignedPerm.reflection_orthogonal_singleton_eq`,
  `SignedPerm.toEuclideanLin_signFlip_eq_reflection`,
  `SignedPerm.toEuclideanLin_adjTransp_eq_reflection`: faithful orthogonal action on
  `EuclideanSpace ℝ (Fin n)` and hyperplane reflection realization of generators.
- `SignedPerm.posRoots`, `SignedPerm.negRoots`, `SignedPerm.allRoots`, `SignedPerm.rootLength`,
  `SignedPerm.rootLength_eq_combinatorial`, `SignedPerm.rootLength_eq_invCount`: type-$B_n$
  positive, negative, and full root sets of cardinalities $n^2$, $n^2$, and $2n^2$, root-inversion
  length $L(w) = |w(\Psi^+) \cap \Psi^-|$, and identification with `SignedPerm.invCount`.
- `SignedPerm.simpleRoot`, `SignedPerm.image_toEuclideanLin_simpleGen_erase`,
  `SignedPerm.rootLength_mul_simpleGen_of_mem_posRoots`,
  `SignedPerm.rootLength_mul_simpleGen_of_mem_negRoots`,
  `SignedPerm.exists_word_length_eq_rootLength`, `SignedPerm.rootLength_listProd_le`,
  `SignedPerm.exists_eraseIdx_of_rootLength_mul_simpleGen_lt`,
  `SignedPerm.rootLength_longestElem`, `SignedPerm.rootLength_eq_sq_iff`: simple roots, step law,
  reduced words, exchange condition, and longest-element length laws.

## References

* Hasan Arslan, Alnour Altoum, Hilal Karakus Arslan, *An Inversion Statistic on the
  Hyperoctahedral Group*, arXiv:2307.05198 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SignedPerm

section CanonicalGenerators

variable {n : ℕ}

/-- The `k`-th coordinate sign-flip $t_k \in B_n$, fixing all coordinates as a permutation and
negating the sign solely at `k`. -/
@[expose] def signFlip {n : ℕ} (k : Fin n) : SignedPerm n := flipGen k

lemma signFlip_def (k : Fin n) : signFlip k = ⟨1, fun m ↦ m == k⟩ := by
  refine SignedPerm.ext rfl (funext fun m ↦ ?_)
  change decide (m = k) = (m == k)
  by_cases h : m = k <;> simp [h]

@[simp, grind =] lemma signFlip_perm (k : Fin n) : (signFlip k).perm = 1 := rfl

@[simp, grind =] lemma signFlip_sign (k m : Fin n) : (signFlip k).sign m = (m == k) := by
  change decide (m = k) = (m == k)
  by_cases h : m = k <;> simp [h]

/-- `signFlip k` coincides with the length-`1` signed interval reversal `signedRevRange k k`. -/
theorem signFlip_eq_signedRevRange (k : Fin n) : signFlip k = signedRevRange k k := by
  refine SignedPerm.ext (by simp) (funext fun m ↦ ?_)
  rw [signFlip_sign, signedRevRange_sign]
  by_cases h : m = k
  · subst h; simp
  · rw [beq_eq_false_iff_ne.mpr h, eq_comm, decide_eq_false_iff_not, ← le_antisymm_iff]
    exact fun hk ↦ h hk.symm

/-- Every coordinate sign-flip `signFlip k` is an involution in `SignedPerm n`. -/
@[simp] theorem signFlip_mul_self (k : Fin n) : signFlip k * signFlip k = 1 :=
  flipGen_mul_self k

@[simp] theorem signFlip_inv (k : Fin n) : (signFlip k)⁻¹ = signFlip k :=
  flipGen_inv k

/-- Coordinate sign-flips pairwise commute in `SignedPerm n`. -/
theorem signFlip_comm (k l : Fin n) : signFlip k * signFlip l = signFlip l * signFlip k :=
  flipGen_comm k l

/-- Signed integer sequence of `signFlip k`, negating entry `k + 1` at `k` and fixing all others. -/
theorem signedVal_signFlip (k m : Fin n) :
    (signFlip k).signedVal m = if m = k then -((m.val : ℤ) + 1) else (m.val : ℤ) + 1 :=
  signedVal_flipGen k m

/-- Conjugating `signFlip k` by `permEmbedHom n β` yields `signFlip (β k)`. -/
theorem permEmbedHom_mul_signFlip_mul_inv (β : Equiv.Perm (Fin n)) (k : Fin n) :
    permEmbedHom n β * signFlip k * (permEmbedHom n β)⁻¹ = signFlip (β k) := by
  refine SignedPerm.ext (by simp [← map_inv]) (funext fun m ↦ ?_)
  simp only [mul_sign, permEmbedHom_sign, permEmbedHom_perm, signFlip_perm, signFlip_sign,
    ← map_inv, Equiv.Perm.one_apply, Bool.false_xor, Bool.xor_false, beq_eq_beq]
  exact ⟨fun h ↦ by simpa using congrArg β h, fun h ↦ by subst h; simp⟩

private lemma signFlip_pow (k : Fin n) (e : ℕ) :
    signFlip k ^ e = if Odd e then signFlip k else 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, ih]
    by_cases ho : Odd e
    · have hno : ¬ Odd (e + 1) := Nat.odd_add_one.not.mpr (not_not.mpr ho)
      simp [ho, hno]
    · have ho1 : Odd (e + 1) := Nat.odd_add_one.mpr ho
      simp [ho, ho1]

private lemma listProd_signFlip_pow_perm (r : Fin n → ℕ) (L : List (Fin n)) :
    ((L.map fun k ↦ signFlip k ^ r k).prod).perm = 1 := by
  induction L with
  | nil => rfl
  | cons k tl ih =>
    rw [List.map_cons, List.prod_cons, mul_perm, ih, signFlip_pow]; split_ifs <;> rfl

private lemma listProd_signFlip_pow_sign (r : Fin n → ℕ) :
    ∀ {L : List (Fin n)}, L.Nodup → ∀ m : Fin n,
      ((L.map fun k ↦ signFlip k ^ r k).prod).sign m =
        if m ∈ L then decide (Odd (r m)) else false
  | [], _, _ => by simp
  | k :: tl, hnd, m => by
    rcases List.nodup_cons.mp hnd with ⟨hnotMem, htl⟩
    rw [List.map_cons, List.prod_cons, mul_sign, listProd_signFlip_pow_perm, Equiv.Perm.one_apply,
      listProd_signFlip_pow_sign r htl, signFlip_pow]
    by_cases hmk : m = k
    · subst hmk; by_cases ho : Odd (r m) <;> simp [ho, hnotMem]
    · have hbeq : (m == k) = false := beq_eq_false_iff_ne.mpr hmk
      by_cases ho : Odd (r k) <;> simp [ho, hmk, hbeq]

/-- Ordered product $\prod_{k=0}^{n-1} t_k^{r_k} \in B_n$ of coordinate sign-flip powers. -/
@[expose] def signProd {n : ℕ} (r : Fin n → ℕ) : SignedPerm n :=
  ((List.finRange n).map fun k ↦ signFlip k ^ r k).prod

lemma signProd_def (r : Fin n → ℕ) :
    signProd r = ((List.finRange n).map fun k ↦ signFlip k ^ r k).prod := rfl

@[simp, grind =] theorem signProd_perm (r : Fin n → ℕ) : (signProd r).perm = 1 :=
  listProd_signFlip_pow_perm r (List.finRange n)

/-- The `m`-th sign bit of `signProd r` records whether the exponent `r m` is odd. -/
theorem signProd_sign (r : Fin n → ℕ) (m : Fin n) :
    (signProd r).sign m = decide (Odd (r m)) := by
  rw [signProd_def, listProd_signFlip_pow_sign r (List.nodup_finRange n)]
  simp [List.mem_finRange]

/-- For `{0, 1}`-valued exponents `r`, `(signProd r).sign m` equals `decide (r m = 1)`. -/
theorem signProd_sign_of_zero_or_one {r : Fin n → ℕ} (hr : ∀ k, r k = 0 ∨ r k = 1) (m : Fin n) :
    (signProd r).sign m = decide (r m = 1) := by
  rcases hr m with hm | hm <;> simp [signProd_sign, hm]

/-- Canonical semidirect decomposition $w = \iota(\pi_w) \prod_{k=0}^{n-1} t_k^{r_k}$ of any
`w : SignedPerm n`. -/
theorem self_eq_permEmbedHom_mul_signProd (w : SignedPerm n) :
    w = permEmbedHom n w.perm * signProd (fun k ↦ if w.sign k then 1 else 0) := by
  refine SignedPerm.ext (by simp) (funext fun m ↦ ?_)
  rw [mul_sign, permEmbedHom_sign, Bool.false_xor, signProd_sign]
  cases w.sign m <;> simp

/-- Uniqueness characterization of the semidirect normal form $w = \iota(\beta) \prod_k t_k^{r_k}$
with binary exponents $r_k \in \{0, 1\}$. -/
theorem eq_permEmbedHom_mul_signProd_iff {w : SignedPerm n} {β : Equiv.Perm (Fin n)} {r : Fin n → ℕ}
    (hr : ∀ k, r k = 0 ∨ r k = 1) :
    w = permEmbedHom n β * signProd r ↔ β = w.perm ∧ ∀ k, r k = if w.sign k then 1 else 0 := by
  constructor
  · intro hw
    have hp : β = w.perm := by simpa using (congrArg SignedPerm.perm hw).symm
    refine ⟨hp, fun k ↦ ?_⟩
    have hs := congrFun (congrArg SignedPerm.sign hw) k
    rw [mul_sign, permEmbedHom_sign, Bool.false_xor, signProd_sign_of_zero_or_one hr] at hs
    rcases hr k with hk0 | hk1 <;> cases hwk : w.sign k
    · rw [hk0]; rfl
    · rw [hk0, hwk] at hs; simp at hs
    · rw [hk1, hwk] at hs; simp at hs
    · rw [hk1]; rfl
  · rintro ⟨rfl, hrw⟩; rw [funext hrw]; exact self_eq_permEmbedHom_mul_signProd w

/-- The `i`-th adjacent transposition $s_i = \iota((i\;\; i + 1)) \in B_n$ for `i : Fin (n - 1)`. -/
@[expose] def adjTransp {n : ℕ} (i : Fin (n - 1)) : SignedPerm n := swapGen i

lemma adjTransp_def (i : Fin (n - 1)) :
    adjTransp i = permEmbedHom n (Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) := by
  refine SignedPerm.ext (by simp [adjTransp]) (funext fun k ↦ by simp [adjTransp])

@[simp, grind =] lemma adjTransp_perm (i : Fin (n - 1)) :
    (adjTransp i).perm = Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := rfl

@[simp, grind =] lemma adjTransp_sign (i : Fin (n - 1)) (k : Fin n) :
    (adjTransp i).sign k = false := rfl

/-- Every adjacent transposition `adjTransp i` is an involution in `SignedPerm n`. -/
@[simp] theorem adjTransp_mul_self (i : Fin (n - 1)) : adjTransp i * adjTransp i = 1 :=
  swapGen_mul_self i

@[simp] theorem adjTransp_inv (i : Fin (n - 1)) : (adjTransp i)⁻¹ = adjTransp i :=
  swapGen_inv i

/-- Conjugating `signFlip i` by `adjTransp i` yields `signFlip (i + 1)`: $s_i t_i s_i = t_{i+1}$. -/
theorem adjTransp_mul_signFlip_mul_adjTransp (i : Fin (n - 1)) :
    adjTransp i * signFlip ⟨i.val, by omega⟩ * adjTransp i = signFlip ⟨i.val + 1, by omega⟩ := by
  rw [adjTransp, signFlip, signFlip, swapGen_conj_flipGen]
  congr 1
  ext
  simp

private def adjTranspOfNat (n m : ℕ) : SignedPerm n :=
  if h : m < n - 1 then adjTransp ⟨m, h⟩ else 1

private lemma attach_reverse_range_adjTransp {k : ℕ} (hk : k < n) :
    (((List.range k).reverse.attach.map fun ⟨m, hm⟩ ↦
        adjTransp (n := n) ⟨m, by
          have := List.mem_range.mp (List.mem_reverse.mp hm); omega⟩)) =
      (List.range k).reverse.map (adjTranspOfNat n) := by
  have hfn : (fun x : {m // m ∈ (List.range k).reverse} ↦
      adjTransp (n := n) ⟨x.val, by
        have := List.mem_range.mp (List.mem_reverse.mp x.property); omega⟩) =
      fun x ↦ adjTranspOfNat n x.val := by
    funext ⟨m, hm⟩
    have hlt : m < n - 1 := by have := List.mem_range.mp (List.mem_reverse.mp hm); omega
    simp [adjTranspOfNat, hlt]
  rw [hfn]; simp

private lemma attach_range_adjTransp {k : ℕ} (hk : k < n) :
    (((List.range k).attach.map fun ⟨m, hm⟩ ↦
        adjTransp (n := n) ⟨m, by have := List.mem_range.mp hm; omega⟩)) =
      (List.range k).map (adjTranspOfNat n) := by
  have hfn : (fun x : {m // m ∈ List.range k} ↦
      adjTransp (n := n) ⟨x.val, by have := List.mem_range.mp x.property; omega⟩) =
      fun x ↦ adjTranspOfNat n x.val := by
    funext ⟨m, hm⟩
    have hlt : m < n - 1 := by have := List.mem_range.mp hm; omega
    simp [adjTranspOfNat, hlt]
  rw [hfn]; simp

/-- Iterated conjugation identity $t_k = s_{k-1} \cdots s_0 t_0 s_0 \cdots s_{k-1}$ expressing
every coordinate sign-flip in terms of `signFlip 0` and adjacent transpositions. -/
theorem signFlip_eq_listProd_conj (k : Fin n) :
    signFlip k =
      (((List.range k.val).reverse.attach.map fun ⟨m, hm⟩ ↦
          adjTransp (n := n) ⟨m, by
            have := List.mem_range.mp (List.mem_reverse.mp hm); omega⟩).prod) *
        signFlip ⟨0, Nat.zero_lt_of_lt k.isLt⟩ *
        (((List.range k.val).attach.map fun ⟨m, hm⟩ ↦
          adjTransp (n := n) ⟨m, by have := List.mem_range.mp hm; omega⟩).prod) := by
  obtain ⟨kv, hkv⟩ := k
  rw [attach_reverse_range_adjTransp hkv, attach_range_adjTransp hkv]
  induction kv with
  | zero => simp
  | succ m ih =>
    have hm : m < n := by omega
    have hlt : m < n - 1 := by omega
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    simp only [adjTranspOfNat, hlt, ↓reduceDIte]
    calc signFlip (⟨m + 1, hkv⟩ : Fin n)
        = adjTransp ⟨m, hlt⟩ * signFlip ⟨m, hm⟩ * adjTransp ⟨m, hlt⟩ :=
            (adjTransp_mul_signFlip_mul_adjTransp ⟨m, hlt⟩).symm
      _ = adjTransp ⟨m, hlt⟩ *
            (((List.range m).reverse.map (adjTranspOfNat n)).prod *
              signFlip ⟨0, Nat.zero_lt_of_lt hkv⟩ *
              ((List.range m).map (adjTranspOfNat n)).prod) * adjTransp ⟨m, hlt⟩ := by rw [ih hm]
      _ = (adjTransp ⟨m, hlt⟩ * ((List.range m).reverse.map (adjTranspOfNat n)).prod) *
            signFlip ⟨0, Nat.zero_lt_of_lt hkv⟩ *
            (((List.range m).map (adjTranspOfNat n)).prod * adjTransp ⟨m, hlt⟩) := by
          simp only [mul_assoc]

/-- The `k`-th canonical simple Coxeter generator of `SignedPerm n`: `signFlip 0` ($t_0$) at
`k = 0`, and `adjTransp (k - 1)` ($s_{k-1}$) for `k ≥ 1`. -/
@[expose] def simpleGen {n : ℕ} (k : Fin n) : SignedPerm n := coxeterSimpleRev k

lemma simpleGen_def (k : Fin n) :
    simpleGen k =
      if hk : k.val = 0 then signFlip ⟨0, Nat.zero_lt_of_lt k.isLt⟩
      else adjTransp ⟨k.val - 1, by omega⟩ := by
  cases n with
  | zero => exact k.elim0
  | succ m =>
    cases k using Fin.cases with
    | zero => simp [simpleGen, signFlip]
    | succ i => simp [simpleGen, adjTransp]

/-- At index `0`, `simpleGen` is `signFlip 0`. -/
theorem simpleGen_zero (hn : 0 < n) : simpleGen ⟨0, hn⟩ = signFlip ⟨0, hn⟩ := by
  cases n with
  | zero => omega
  | succ m => exact rfl

/-- At index `i + 1`, `simpleGen` is `adjTransp i`. -/
theorem simpleGen_succ (i : Fin (n - 1)) : simpleGen ⟨i.val + 1, by omega⟩ = adjTransp i := by
  cases n with
  | zero => exact i.elim0
  | succ m => exact coxeterSimpleRev_succ i

/-- Every simple generator `simpleGen k` is an involution in `SignedPerm n`. -/
@[simp] theorem simpleGen_mul_self (k : Fin n) : simpleGen k * simpleGen k = 1 :=
  coxeterSimpleRev_mul_self k

@[simp] theorem simpleGen_inv (k : Fin n) : (simpleGen k)⁻¹ = simpleGen k :=
  coxeterSimpleRev_inv k

/-- The indexing `k ↦ simpleGen k` of the canonical simple generators is injective. -/
theorem simpleGen_injective : Function.Injective (simpleGen (n := n)) :=
  coxeterSimpleRev_injective

/-- The canonical simple generating set $S = \{t_0, s_0, \dots, s_{n-2}\} \subseteq B_n$. -/
@[expose] def simpleGenerators (n : ℕ) : Set (SignedPerm n) := Set.range (simpleGen (n := n))

lemma simpleGenerators_def (n : ℕ) : simpleGenerators n = Set.range (simpleGen (n := n)) := rfl

@[grind =] lemma mem_simpleGenerators_iff {w : SignedPerm n} :
    w ∈ simpleGenerators n ↔ ∃ k : Fin n, simpleGen k = w := Iff.rfl

/-- Every coordinate sign-flip `signFlip k` lies in `Subgroup.closure (simpleGenerators n)`. -/
theorem signFlip_mem_closure_simpleGenerators (k : Fin n) :
    signFlip k ∈ Subgroup.closure (simpleGenerators n) := by
  rw [signFlip_eq_listProd_conj k]
  refine mul_mem (mul_mem (Subgroup.list_prod_mem _ fun x hx ↦ ?_) ?_)
    (Subgroup.list_prod_mem _ fun x hx ↦ ?_)
  · rcases List.mem_map.mp hx with ⟨⟨m, hm⟩, _, rfl⟩
    have hlt : m < n - 1 := by have := List.mem_range.mp (List.mem_reverse.mp hm); omega
    exact Subgroup.subset_closure ⟨⟨m + 1, by omega⟩, simpleGen_succ ⟨m, hlt⟩⟩
  · exact Subgroup.subset_closure
      ⟨⟨0, Nat.zero_lt_of_lt k.isLt⟩, simpleGen_zero (Nat.zero_lt_of_lt k.isLt)⟩
  · rcases List.mem_map.mp hx with ⟨⟨m, hm⟩, _, rfl⟩
    have hlt : m < n - 1 := by have := List.mem_range.mp hm; omega
    exact Subgroup.subset_closure ⟨⟨m + 1, by omega⟩, simpleGen_succ ⟨m, hlt⟩⟩

/-- The `0`-th Adin–Roichman flag generator `flagGen 0` coincides with `signFlip 0`. -/
theorem flagGen_zero_eq_signFlip (hn : 0 < n) : flagGen ⟨0, hn⟩ = signFlip ⟨0, hn⟩ := by
  refine eq_of_forall_signedVal fun k ↦ ?_
  rw [signedVal_flagGen, signedVal_signFlip]
  by_cases hk : k.val = 0 <;> simp [Fin.ext_iff, hk]

/-- Recursive step $\sigma_{m+1} = s_m \sigma_m$ relating consecutive flag generators. -/
theorem flagGen_succ_eq_adjTransp_mul {m : ℕ} (hm : m + 1 < n) :
    flagGen ⟨m + 1, hm⟩ = adjTransp ⟨m, by omega⟩ * flagGen ⟨m, by omega⟩ := by
  refine eq_of_forall_signedVal fun k ↦ ?_
  rw [signedVal_mul, adjTransp_def, signedVal_permEmbedHom, signedVal_flagGen, flagGen_sign,
    flagGen_perm, flagGenPerm_apply]
  by_cases hk0 : k.val = 0
  · simp [hk0, Equiv.swap_apply_left]
  · by_cases hkm : k.val ≤ m
    · have h1 : (⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin n) ≠
          ⟨m, by omega⟩ := by simp [Fin.ext_iff]; omega
      have h2 : (⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin n) ≠
          ⟨m + 1, hm⟩ := by simp [Fin.ext_iff]; omega
      have hkm1 : k.val ≤ m + 1 := by omega
      simp only [hk0, hkm, hkm1, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul,
        Equiv.swap_apply_of_ne_of_ne h1 h2]
      omega
    · by_cases hk1 : k.val = m + 1
      · have hkeq : k = ⟨m + 1, hm⟩ := Fin.ext hk1
        subst hkeq; simp [hkm, Equiv.swap_apply_right]
      · have hnotle : ¬ k.val ≤ m + 1 := by omega
        have h1 : k ≠ ⟨m, by omega⟩ := by simp [Fin.ext_iff]; omega
        have h2 : k ≠ ⟨m + 1, hm⟩ := by simp [Fin.ext_iff]; omega
        simp [hk0, hkm, hnotle, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Explicit simple-generator factorization $\sigma_i = s_{i-1} \cdots s_1 s_0 t_0$ of
`flagGen i`. -/
theorem flagGen_eq_listProd (i : Fin n) :
    flagGen i =
      (((List.range i.val).reverse.attach.map fun ⟨m, hm⟩ ↦
          adjTransp (n := n) ⟨m, by
            have := List.mem_range.mp (List.mem_reverse.mp hm); omega⟩).prod) *
        signFlip ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := by
  obtain ⟨iv, hiv⟩ := i
  rw [attach_reverse_range_adjTransp hiv]
  induction iv with
  | zero => simp [flagGen_zero_eq_signFlip hiv]
  | succ m ih =>
    have hm : m < n := by omega
    have hlt : m < n - 1 := by omega
    rw [flagGen_succ_eq_adjTransp_mul hiv, ih hm, List.range_succ, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons]
    simp [adjTranspOfNat, hlt, mul_assoc]

/-- `simpleGenerators n` generates the entire hyperoctahedral group `SignedPerm n`. -/
theorem closure_simpleGenerators (n : ℕ) : Subgroup.closure (simpleGenerators n) = ⊤ := by
  refine top_unique ?_
  rw [← closure_range_flagGen n, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  rw [flagGen_eq_listProd i]
  refine mul_mem (Subgroup.list_prod_mem _ fun x hx ↦ ?_) ?_
  · rcases List.mem_map.mp hx with ⟨⟨m, hm⟩, _, rfl⟩
    have hlt : m < n - 1 := by have := List.mem_range.mp (List.mem_reverse.mp hm); omega
    exact Subgroup.subset_closure ⟨⟨m + 1, by omega⟩, simpleGen_succ ⟨m, hlt⟩⟩
  · exact Subgroup.subset_closure
      ⟨⟨0, Nat.zero_lt_of_lt i.isLt⟩, simpleGen_zero (Nat.zero_lt_of_lt i.isLt)⟩

/-- The central longest element $w_0 = (\mathrm{id}, \mathrm{true}) \in B_n$. -/
@[expose] def longestElem (n : ℕ) : SignedPerm n := longestElement n

lemma longestElem_def (n : ℕ) : longestElem n = ⟨1, fun _ ↦ true⟩ := rfl

@[simp, grind =] lemma longestElem_perm (n : ℕ) : (longestElem n).perm = 1 := rfl

@[simp, grind =] lemma longestElem_sign (n : ℕ) (k : Fin n) : (longestElem n).sign k = true := rfl

/-- `longestElem n` equals the full sign-flip product $t_0 t_1 \cdots t_{n-1}$. -/
theorem longestElem_eq_signProd (n : ℕ) : longestElem n = signProd (fun _ ↦ 1) :=
  SignedPerm.ext (by simp) (funext fun m ↦ by simp [signProd_sign])

/-- `longestElem n` is an involution in `SignedPerm n`. -/
@[simp] theorem longestElem_mul_self (n : ℕ) : longestElem n * longestElem n = 1 :=
  longestElement_mul_self n

@[simp] theorem longestElem_inv (n : ℕ) : (longestElem n)⁻¹ = longestElem n :=
  longestElement_inv n

/-- Signed integer sequence $v_{w_0}(k) = -(k + 1)$ of `longestElem n`. -/
@[simp, grind =] theorem signedVal_longestElem (k : Fin n) :
    (longestElem n).signedVal k = -((k.val : ℤ) + 1) :=
  signedVal_longestElement n k

/-- `longestElem n` lies in the center of `SignedPerm n`. -/
theorem longestElem_mem_center (n : ℕ) : longestElem n ∈ Subgroup.center (SignedPerm n) :=
  Subgroup.mem_center_iff.mpr fun w ↦ (longestElement_mul_comm w).symm

/-- Concrete `SignedPerm 3` witness verifying the flag factorization $\sigma_2 = s_1 s_0 t_0$,
the conjugation $t_2 = s_1 s_0 t_0 s_0 s_1$, and $w_0 = t_0 t_1 t_2$. -/
theorem flagGen_and_longestElem_finThree :
    flagGen (2 : Fin 3) = adjTransp 1 * adjTransp 0 * signFlip 0 ∧
      signFlip (2 : Fin 3) = adjTransp 1 * adjTransp 0 * signFlip 0 * adjTransp 0 * adjTransp 1 ∧
      longestElem 3 = signFlip 0 * signFlip 1 * signFlip 2 := by
  decide

end CanonicalGenerators

noncomputable section EuclideanRootsAndCoxeter

/-- Classical decidable equality on `EuclideanSpace ℝ (Fin n)` scoped to `SignedPerm` for finite
root-set operations. -/
scoped instance (priority := low) instDecidableEqEuclideanSpace (n : ℕ) :
    DecidableEq (EuclideanSpace ℝ (Fin n)) :=
  Classical.decEq _

section EuclideanRepresentationAndRoots

variable {n : ℕ}

/-- The `k`-th standard orthonormal basis vector $e_k$ of `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def stdBasis {n : ℕ} (k : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single k (1 : ℝ)

lemma stdBasis_def (k : Fin n) : stdBasis k = EuclideanSpace.single k (1 : ℝ) := rfl

@[simp] lemma stdBasis_apply (k m : Fin n) :
    stdBasis k m = if m = k then (1 : ℝ) else 0 := by
  simp [stdBasis_def, PiLp.single_apply]

@[simp] lemma inner_stdBasis_left (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (stdBasis k) x = x k := by simp [stdBasis_def, EuclideanSpace.inner_single_left]

@[simp] lemma inner_stdBasis_right (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    inner ℝ x (stdBasis k) = x k := by simp [stdBasis_def, EuclideanSpace.inner_single_right]

@[simp] lemma norm_stdBasis (k : Fin n) : ‖stdBasis k‖ = 1 :=
  EuclideanSpace.orthonormal_single.norm_eq_one k

private lemma sum_stdBasis (x : EuclideanSpace ℝ (Fin n)) :
    (∑ k : Fin n, x k • stdBasis k) = x := by ext m; simp

private lemma linearIsometryEquiv_ext_stdBasis
    {f g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : ∀ k : Fin n, f (stdBasis k) = g (stdBasis k)) : f = g := by
  ext x; rw [← sum_stdBasis x, map_sum, map_sum]; simp_rw [map_smul, h]

/-- Faithful orthogonal Euclidean representation $B_n \hookrightarrow \mathrm{O}(\mathbb{R}^n)$
sending $e_k \mapsto (-1)^{\varepsilon(k)} e_{\pi(k)}$ for $w = (\pi, \varepsilon) \in B_n$. -/
@[expose] def toEuclideanLin (n : ℕ) :
    SignedPerm n →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) where
  toFun w :=
    { toFun := fun x ↦ WithLp.toLp 2 fun m ↦
        (if w.sign (w.perm⁻¹ m) then (-1 : ℝ) else 1) * x (w.perm⁻¹ m)
      invFun := fun x ↦ WithLp.toLp 2 fun k ↦
        (if w.sign k then (-1 : ℝ) else 1) * x (w.perm k)
      left_inv := fun x ↦ by
        ext k
        change (if w.sign k then (-1 : ℝ) else 1) *
          ((if w.sign (w.perm⁻¹ (w.perm k)) then (-1 : ℝ) else 1) *
            x (w.perm⁻¹ (w.perm k))) = x k
        rw [show w.perm⁻¹ (w.perm k) = k from Equiv.symm_apply_apply w.perm k]
        split_ifs <;> ring
      right_inv := fun x ↦ by
        ext m
        change (if w.sign (w.perm⁻¹ m) then (-1 : ℝ) else 1) *
          ((if w.sign (w.perm⁻¹ m) then (-1 : ℝ) else 1) *
            x (w.perm (w.perm⁻¹ m))) = x m
        rw [show w.perm (w.perm⁻¹ m) = m from Equiv.apply_symm_apply w.perm m]
        split_ifs <;> ring
      map_add' := fun x y ↦ by ext m; simp [mul_add]
      map_smul' := fun r x ↦ by ext m; simp
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp w.perm⁻¹ fun k ↦ (x k) ^ 2]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        change ((if w.sign (w.perm⁻¹ m) then (-1 : ℝ) else 1) * x (w.perm⁻¹ m)) ^ 2 =
          (x (w.perm⁻¹ m)) ^ 2
        split_ifs <;> ring }
  map_one' := LinearIsometryEquiv.ext fun (x : EuclideanSpace ℝ (Fin n)) ↦
    PiLp.ext fun m ↦ one_mul (x m)
  map_mul' a b := LinearIsometryEquiv.ext fun (x : EuclideanSpace ℝ (Fin n)) ↦
    PiLp.ext fun m ↦ by
      change (if (a * b).sign ((a * b).perm⁻¹ m) then (-1 : ℝ) else 1) * x ((a * b).perm⁻¹ m) =
        (if a.sign (a.perm⁻¹ m) then (-1 : ℝ) else 1) *
          ((if b.sign (b.perm⁻¹ (a.perm⁻¹ m)) then (-1 : ℝ) else 1) * x (b.perm⁻¹ (a.perm⁻¹ m)))
      rw [mul_perm, mul_inv_rev, Equiv.Perm.mul_apply, mul_sign,
        show b.perm (b.perm⁻¹ (a.perm⁻¹ m)) = a.perm⁻¹ m from
          Equiv.apply_symm_apply b.perm (a.perm⁻¹ m)]
      cases a.sign (a.perm⁻¹ m) <;> cases b.sign (b.perm⁻¹ (a.perm⁻¹ m)) <;> dsimp <;> ring

/-- Coordinate evaluation of the orthogonal Euclidean action `toEuclideanLin n w`. -/
lemma toEuclideanLin_apply (w : SignedPerm n) (x : EuclideanSpace ℝ (Fin n)) (m : Fin n) :
    toEuclideanLin n w x m =
      (if w.sign (w.perm⁻¹ m) then (-1 : ℝ) else 1) * x (w.perm⁻¹ m) := rfl

private lemma toEuclideanLin_inv_apply (w : SignedPerm n) (x : EuclideanSpace ℝ (Fin n)) :
    toEuclideanLin n w⁻¹ (toEuclideanLin n w x) = x := by
  rw [← Function.comp_apply (f := toEuclideanLin n w⁻¹), ← LinearIsometryEquiv.coe_mul,
    ← map_mul, inv_mul_cancel, map_one, LinearIsometryEquiv.coe_one, id_eq]

private lemma toEuclideanLin_apply_inv (w : SignedPerm n) (x : EuclideanSpace ℝ (Fin n)) :
    toEuclideanLin n w (toEuclideanLin n w⁻¹ x) = x := by
  have h := toEuclideanLin_inv_apply w⁻¹ x
  rwa [inv_inv] at h

/-- Action of `toEuclideanLin n w` on `stdBasis k`: $w(e_k) = (-1)^{\varepsilon(k)} e_{\pi(k)}$. -/
@[simp] theorem toEuclideanLin_stdBasis (w : SignedPerm n) (k : Fin n) :
    toEuclideanLin n w (stdBasis k) =
      (if w.sign k then (-1 : ℝ) else 1) • stdBasis (w.perm k) := by
  ext m
  rw [toEuclideanLin_apply, stdBasis_apply, PiLp.smul_apply, stdBasis_apply, smul_eq_mul]
  by_cases hm : m = w.perm k
  · subst hm; simp
  · have hne : w.perm.symm m ≠ k := fun h ↦ hm (by rw [← h, Equiv.apply_symm_apply])
    change (if w.sign (w.perm.symm m) then (-1 : ℝ) else 1) *
        (if w.perm.symm m = k then 1 else 0) =
      (if w.sign k then (-1 : ℝ) else 1) * (if m = w.perm k then 1 else 0)
    simp [hm, hne]

/-- Strict-positivity grading vector $\rho = \sum_{m=0}^{n-1} (m + 1) e_m \in \mathbb{R}^n$. -/
@[expose] def rhoVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  ∑ m : Fin n, ((m.val : ℝ) + 1) • stdBasis m

lemma rhoVec_def (n : ℕ) : rhoVec n = ∑ m : Fin n, ((m.val : ℝ) + 1) • stdBasis m := rfl

private lemma inner_rhoVec_stdBasis (k : Fin n) :
    inner ℝ (rhoVec n) (stdBasis k) = (k.val : ℝ) + 1 := by
  simp [rhoVec_def, sum_inner, inner_smul_left]

/-- Pairing `rhoVec n` against `toEuclideanLin n w (stdBasis k)` recovers `w.signedVal k`. -/
theorem inner_rhoVec_toEuclideanLin_stdBasis (w : SignedPerm n) (k : Fin n) :
    inner ℝ (rhoVec n) (toEuclideanLin n w (stdBasis k)) = (w.signedVal k : ℝ) := by
  rw [toEuclideanLin_stdBasis, inner_smul_right, inner_rhoVec_stdBasis, signedVal_def]
  split_ifs <;> push_cast <;> ring

/-- The orthogonal Euclidean representation `toEuclideanLin n` is injective (faithful). -/
theorem toEuclideanLin_injective (n : ℕ) : Function.Injective (toEuclideanLin n) := by
  intro a b h
  refine eq_of_forall_signedVal fun k ↦ Int.cast_injective (α := ℝ) ?_
  rw [← inner_rhoVec_toEuclideanLin_stdBasis, ← inner_rhoVec_toEuclideanLin_stdBasis, h]

/-- Explicit hyperplane reflection formula across $\alpha^\perp = (\mathbb{R} \cdot \alpha)^\perp$
for any nonzero $\alpha \in \mathbb{R}^n$:
$s_\alpha(x) = x - \frac{2 \langle x, \alpha \rangle}{\langle \alpha, \alpha \rangle} \alpha$. -/
theorem reflection_orthogonal_singleton_eq {α : EuclideanSpace ℝ (Fin n)} (hα : α ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    (ℝ ∙ α)ᗮ.reflection x = x - (2 * inner ℝ x α / inner ℝ α α) • α := by
  set c : ℝ := inner ℝ x α / inner ℝ α α
  have hmem : x - c • α ∈ (ℝ ∙ α)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, div_mul_cancel₀ _ (inner_self_ne_zero.mpr hα), sub_self]
  conv_lhs => rw [(sub_add_cancel x (c • α)).symm]
  rw [map_add, Submodule.reflection_mem_subspace_eq_self hmem, map_smul,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg, smul_neg, ← sub_eq_add_neg,
    sub_sub, ← add_smul]
  congr 2; ring

/-- Each coordinate sign-flip `signFlip k` acts as the orthogonal reflection across $e_k^\perp$. -/
theorem toEuclideanLin_signFlip_eq_reflection (k : Fin n) :
    toEuclideanLin n (signFlip k) = (ℝ ∙ stdBasis k)ᗮ.reflection := by
  refine linearIsometryEquiv_ext_stdBasis fun m ↦ ?_
  by_cases hmk : m = k
  · subst hmk; simp [Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  · have horth : stdBasis m ∈ (ℝ ∙ stdBasis k)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]; simp [Ne.symm hmk]
    rw [toEuclideanLin_stdBasis, Submodule.reflection_mem_subspace_eq_self horth]
    simp [beq_eq_false_iff_ne.mpr hmk]

/-- Each adjacent transposition `adjTransp i` acts as the orthogonal reflection across
$(e_{i+1} - e_i)^\perp$. -/
theorem toEuclideanLin_adjTransp_eq_reflection (i : Fin (n - 1)) :
    toEuclideanLin n (adjTransp i) =
      (ℝ ∙ (stdBasis ⟨i.val + 1, by omega⟩ - stdBasis ⟨i.val, by omega⟩))ᗮ.reflection := by
  set u : EuclideanSpace ℝ (Fin n) := stdBasis ⟨i.val + 1, by omega⟩
  set v : EuclideanSpace ℝ (Fin n) := stdBasis ⟨i.val, by omega⟩
  have huv : (ℝ ∙ (u - v))ᗮ.reflection u = v := Submodule.reflection_sub (by simp [u, v])
  refine linearIsometryEquiv_ext_stdBasis fun m ↦ ?_
  by_cases hm1 : m = ⟨i.val + 1, by omega⟩
  · subst hm1; simpa [u, v, Equiv.swap_apply_right] using huv.symm
  · by_cases hm0 : m = ⟨i.val, by omega⟩
    · subst hm0
      have hvu : (ℝ ∙ (u - v))ᗮ.reflection v = u := by
        simpa using (congrArg (ℝ ∙ (u - v))ᗮ.reflection huv).symm
      simpa [u, v, Equiv.swap_apply_left] using hvu.symm
    · have horth : stdBasis m ∈ (ℝ ∙ (u - v))ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right]
        simp [u, v, Ne.symm hm1, Ne.symm hm0]
      rw [toEuclideanLin_stdBasis, Submodule.reflection_mem_subspace_eq_self horth]
      simp [adjTransp, Equiv.swap_apply_of_ne_of_ne hm0 hm1]

/-- Positive roots $\Psi^+ = \{e_l\} \cup \{e_j - e_i, e_j + e_i : i < j\}$ of type $B_n$. -/
@[expose] def posRoots (n : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  Finset.univ.image (stdBasis (n := n)) ∪
    ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
      fun p ↦ stdBasis p.2 - stdBasis p.1) ∪
    ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
      fun p ↦ stdBasis p.2 + stdBasis p.1)

lemma posRoots_def (n : ℕ) :
    posRoots n =
      Finset.univ.image (stdBasis (n := n)) ∪
        ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
          fun p ↦ stdBasis p.2 - stdBasis p.1) ∪
        ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
          fun p ↦ stdBasis p.2 + stdBasis p.1) := rfl

/-- Negative roots $\Psi^- = -\Psi^+$ of type $B_n$ in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def negRoots (n : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) := (posRoots n).image (- ·)

lemma negRoots_def (n : ℕ) : negRoots n = (posRoots n).image (- ·) := rfl

/-- Full root system $\Psi = \Psi^+ \cup \Psi^-$ of type $B_n$ in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def allRoots (n : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) := posRoots n ∪ negRoots n

lemma allRoots_def (n : ℕ) : allRoots n = posRoots n ∪ negRoots n := rfl

/-- Membership characterization of the type-$B_n$ positive root set `posRoots n`. -/
theorem mem_posRoots_iff {γ : EuclideanSpace ℝ (Fin n)} :
    γ ∈ posRoots n ↔
      (∃ l : Fin n, γ = stdBasis l) ∨
      (∃ i j : Fin n, i < j ∧ γ = stdBasis j - stdBasis i) ∨
      (∃ i j : Fin n, i < j ∧ γ = stdBasis j + stdBasis i) := by
  simp only [posRoots_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_filter, Prod.exists, or_assoc, eq_comm]

/-- A vector belongs to `negRoots n` if and only if its negation belongs to `posRoots n`. -/
theorem mem_negRoots_iff {γ : EuclideanSpace ℝ (Fin n)} : γ ∈ negRoots n ↔ -γ ∈ posRoots n := by
  simp only [negRoots_def, Finset.mem_image]
  exact ⟨fun ⟨β, hβ, h⟩ ↦ by rwa [← h, neg_neg], fun h ↦ ⟨-γ, h, neg_neg γ⟩⟩

/-- Negating a vector places it in `negRoots n` if and only if it lies in `posRoots n`. -/
@[simp] theorem neg_mem_negRoots_iff {γ : EuclideanSpace ℝ (Fin n)} :
    -γ ∈ negRoots n ↔ γ ∈ posRoots n := by rw [mem_negRoots_iff, neg_neg]

/-- Negating a vector places it in `posRoots n` if and only if it lies in `negRoots n`. -/
@[simp] theorem neg_mem_posRoots_iff {γ : EuclideanSpace ℝ (Fin n)} :
    -γ ∈ posRoots n ↔ γ ∈ negRoots n := mem_negRoots_iff.symm

/-- Every positive root $\gamma \in \Psi^+$ has strictly positive inner product with `rhoVec n`. -/
theorem inner_rhoVec_pos_of_mem_posRoots {γ : EuclideanSpace ℝ (Fin n)} (hγ : γ ∈ posRoots n) :
    0 < inner ℝ (rhoVec n) γ := by
  rcases mem_posRoots_iff.mp hγ with ⟨l, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · rw [inner_rhoVec_stdBasis]; positivity
  · rw [inner_sub_right, inner_rhoVec_stdBasis, inner_rhoVec_stdBasis]
    have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    linarith
  · rw [inner_add_right, inner_rhoVec_stdBasis, inner_rhoVec_stdBasis]; positivity

/-- Every negative root $\gamma \in \Psi^-$ has strictly negative inner product with `rhoVec n`. -/
theorem inner_rhoVec_neg_of_mem_negRoots {γ : EuclideanSpace ℝ (Fin n)} (hγ : γ ∈ negRoots n) :
    inner ℝ (rhoVec n) γ < 0 := by
  have h := inner_rhoVec_pos_of_mem_posRoots (mem_negRoots_iff.mp hγ)
  rw [inner_neg_right] at h; linarith

/-- `posRoots n` and `negRoots n` are disjoint. -/
theorem disjoint_posRoots_negRoots (n : ℕ) : Disjoint (posRoots n) (negRoots n) :=
  Finset.disjoint_left.mpr fun _ hp hn ↦
    lt_asymm (inner_rhoVec_pos_of_mem_posRoots hp) (inner_rhoVec_neg_of_mem_negRoots hn)

private def rootOfPair (p : Fin n × Fin n) : EuclideanSpace ℝ (Fin n) :=
  if p.1 = p.2 then stdBasis p.1
  else if p.1 < p.2 then stdBasis p.2 - stdBasis p.1
  else stdBasis p.1 + stdBasis p.2

private lemma posRoots_eq_image_rootOfPair (n : ℕ) :
    posRoots n = Finset.univ.image (rootOfPair (n := n)) := by
  ext γ; rw [mem_posRoots_iff, Finset.mem_image]
  constructor
  · rintro (⟨l, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · exact ⟨(l, l), Finset.mem_univ _, by simp [rootOfPair]⟩
    · exact ⟨(i, j), Finset.mem_univ _, by simp [rootOfPair, hij.ne, hij]⟩
    · exact ⟨(j, i), Finset.mem_univ _, by simp [rootOfPair, hij.ne', not_lt_of_gt hij]⟩
  · rintro ⟨⟨a, b⟩, _, rfl⟩
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inr (Or.inl ⟨a, b, hab, by simp [rootOfPair, hab.ne, hab]⟩)
    · exact Or.inl ⟨a, by simp [rootOfPair]⟩
    · exact Or.inr (Or.inr ⟨b, a, hba, by simp [rootOfPair, hba.ne', not_lt_of_gt hba]⟩)

private lemma norm_sq_rootOfPair (p : Fin n × Fin n) :
    ‖rootOfPair p‖ ^ 2 = if p.1 = p.2 then 1 else 2 := by
  rcases p with ⟨a, b⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hrop : rootOfPair (a, b) = stdBasis b - stdBasis a := by simp [rootOfPair, hab.ne, hab]
    rw [hrop, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_stdBasis_left, stdBasis_apply, hab.ne,
      hab.ne', ↓reduceIte]
    norm_num
  · simp [rootOfPair]
  · have hrop : rootOfPair (a, b) = stdBasis a + stdBasis b := by
      simp [rootOfPair, hba.ne', not_lt_of_gt hba]
    rw [hrop, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_stdBasis_left, stdBasis_apply, hba.ne,
      hba.ne', ↓reduceIte]
    norm_num

private lemma coordSum_rootOfPair (p : Fin n × Fin n) :
    (∑ m : Fin n, rootOfPair p m) =
      if p.1 = p.2 then 1 else if p.1 < p.2 then 0 else 2 := by
  rcases p with ⟨a, b⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp [rootOfPair, hab.ne, hab, Finset.sum_sub_distrib]
  · simp [rootOfPair]
  · simp [rootOfPair, hba.ne', not_lt_of_gt hba, Finset.sum_add_distrib]; norm_num

private lemma rootOfPair_injective (n : ℕ) : Function.Injective (rootOfPair (n := n)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have hnsq := congrArg (fun x ↦ ‖x‖ ^ 2) h
  rw [norm_sq_rootOfPair, norm_sq_rootOfPair] at hnsq
  have hsum := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ m : Fin n, x m) h
  rw [coordSum_rootOfPair, coordSum_rootOfPair] at hsum
  rcases lt_trichotomy a b with hab | rfl | hba <;>
    rcases lt_trichotomy c d with hcd | rfl | hdc
  · simp only [rootOfPair, hab.ne, hab, hcd.ne, hcd, ↓reduceIte] at h
    have hac : a = c := by
      by_contra hne
      have ha := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x a) h
      simp only [PiLp.sub_apply, stdBasis_apply, hab.ne, ↓reduceIte, zero_sub, hne, sub_zero] at ha
      split_ifs at ha <;> norm_num at ha
    subst hac
    have hb := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x b) h
    have hbd : b = d := by
      by_contra hne
      simp [PiLp.sub_apply, stdBasis_apply, hab.ne', hne] at hb
    subst hbd; rfl
  · simp [hab.ne] at hnsq
  · simp [hab.ne, hab, hdc.ne', not_lt_of_gt hdc] at hsum
  · simp [hcd.ne] at hnsq
  · simp only [rootOfPair, ↓reduceIte] at h
    have hac : a = c := by
      by_contra hne
      have ha := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x a) h
      simp [stdBasis_apply, hne] at ha
    subst hac; rfl
  · simp [hdc.ne'] at hnsq
  · simp [hba.ne', not_lt_of_gt hba, hcd.ne, hcd] at hsum
  · simp [hba.ne'] at hnsq
  · simp only [rootOfPair, hba.ne', not_lt_of_gt hba, hdc.ne', not_lt_of_gt hdc, ↓reduceIte] at h
    have ha_mem : a = c ∨ a = d := by
      by_contra! hne
      have ha := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x a) h
      simp [PiLp.add_apply, stdBasis_apply, hba.ne', hne.1, hne.2] at ha
    have hb_mem : b = c ∨ b = d := by
      by_contra! hne
      have hb := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x b) h
      simp [PiLp.add_apply, stdBasis_apply, hba.ne, hne.1, hne.2] at hb
    rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
    · exact absurd rfl hba.ne
    · rfl
    · exact absurd (lt_trans hba hdc) (lt_irrefl _)
    · exact absurd rfl hba.ne

/-- The type-$B_n$ positive root set `posRoots n` has cardinality `n ^ 2`. -/
@[simp] theorem card_posRoots (n : ℕ) : (posRoots n).card = n ^ 2 := by
  rw [posRoots_eq_image_rootOfPair, Finset.card_image_of_injective _ (rootOfPair_injective n),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

/-- The type-$B_n$ negative root set `negRoots n` has cardinality `n ^ 2`. -/
@[simp] theorem card_negRoots (n : ℕ) : (negRoots n).card = n ^ 2 := by
  rw [negRoots_def, Finset.card_image_of_injective _ neg_injective, card_posRoots]

/-- The full type-$B_n$ root system `allRoots n` has cardinality `2 * n ^ 2`. -/
@[simp] theorem card_allRoots (n : ℕ) : (allRoots n).card = 2 * n ^ 2 := by
  rw [allRoots_def, Finset.card_union_of_disjoint (disjoint_posRoots_negRoots n), card_posRoots,
    card_negRoots, two_mul]

private lemma neg_mem_allRoots_iff {γ : EuclideanSpace ℝ (Fin n)} :
    -γ ∈ allRoots n ↔ γ ∈ allRoots n := by simp [allRoots_def, or_comm]

private lemma pm_stdBasis_mem_allRoots {p q : Fin n} (hpq : p ≠ q) {a b : ℝ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a • stdBasis p + b • stdBasis q ∈ allRoots n := by
  have hord : ∀ {u v : Fin n}, u < v → ∀ {c d : ℝ}, (c = 1 ∨ c = -1) → (d = 1 ∨ d = -1) →
      c • stdBasis u + d • stdBasis v ∈ allRoots n := by
    intro u v huv c d hc hd
    rw [allRoots_def, Finset.mem_union]
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact Or.inl (mem_posRoots_iff.mpr (Or.inr (Or.inr ⟨u, v, huv, by simp [add_comm]⟩)))
    · exact Or.inr (mem_negRoots_iff.mpr (mem_posRoots_iff.mpr
        (Or.inr (Or.inl ⟨u, v, huv, by simp; abel⟩))))
    · exact Or.inl (mem_posRoots_iff.mpr
        (Or.inr (Or.inl ⟨u, v, huv, by simp [sub_eq_add_neg, add_comm]⟩)))
    · exact Or.inr (mem_negRoots_iff.mpr (mem_posRoots_iff.mpr
        (Or.inr (Or.inr ⟨u, v, huv, by simp [add_comm]⟩))))
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact hord hlt ha hb
  · rw [add_comm]; exact hord hgt hb ha

private lemma toEuclideanLin_mem_allRoots_of_mem (w : SignedPerm n)
    {γ : EuclideanSpace ℝ (Fin n)} (hγ : γ ∈ allRoots n) :
    toEuclideanLin n w γ ∈ allRoots n := by
  have hpos : ∀ {β : EuclideanSpace ℝ (Fin n)}, β ∈ posRoots n →
      toEuclideanLin n w β ∈ allRoots n := by
    intro β hβ
    have hs : ∀ k : Fin n,
        (if w.sign k then (-1 : ℝ) else 1) = 1 ∨ (if w.sign k then (-1 : ℝ) else 1) = -1 :=
      fun k ↦ by split_ifs <;> simp
    rcases mem_posRoots_iff.mp hβ with ⟨l, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · rw [toEuclideanLin_stdBasis, allRoots_def, Finset.mem_union]
      cases w.sign l
      · exact Or.inl (mem_posRoots_iff.mpr (Or.inl ⟨w.perm l, by simp⟩))
      · exact Or.inr (mem_negRoots_iff.mpr (mem_posRoots_iff.mpr (Or.inl ⟨w.perm l, by simp⟩)))
    · rw [map_sub, toEuclideanLin_stdBasis, toEuclideanLin_stdBasis, sub_eq_add_neg, ← neg_smul]
      refine pm_stdBasis_mem_allRoots (w.perm.injective.ne hij.ne') (hs j) ?_
      rcases hs i with h | h <;> [right; left] <;> linarith
    · rw [map_add, toEuclideanLin_stdBasis, toEuclideanLin_stdBasis]
      exact pm_stdBasis_mem_allRoots (w.perm.injective.ne hij.ne') (hs j) (hs i)
  rcases Finset.mem_union.mp hγ with hp | hn
  · exact hpos hp
  · rw [← neg_mem_allRoots_iff, ← map_neg]; exact hpos (mem_negRoots_iff.mp hn)

/-- Every signed permutation preserves membership in the full root system `allRoots n`. -/
@[simp] theorem toEuclideanLin_mem_allRoots_iff (w : SignedPerm n)
    (γ : EuclideanSpace ℝ (Fin n)) :
    toEuclideanLin n w γ ∈ allRoots n ↔ γ ∈ allRoots n :=
  ⟨fun h ↦ toEuclideanLin_inv_apply w γ ▸ toEuclideanLin_mem_allRoots_of_mem w⁻¹ h,
    toEuclideanLin_mem_allRoots_of_mem w⟩

/-- Every signed permutation `w : SignedPerm n` permutes `allRoots n` onto itself. -/
theorem image_toEuclideanLin_allRoots (w : SignedPerm n) :
    (allRoots n).image (toEuclideanLin n w) = allRoots n := by
  ext β; simp only [Finset.mem_image]
  exact ⟨fun ⟨γ, hγ, h⟩ ↦ h ▸ (toEuclideanLin_mem_allRoots_iff w γ).mpr hγ,
    fun hβ ↦ ⟨toEuclideanLin n w⁻¹ β, (toEuclideanLin_mem_allRoots_iff w⁻¹ β).mpr hβ,
      toEuclideanLin_apply_inv w β⟩⟩

private lemma mem_negRoots_iff_inner_rhoVec_neg_of_mem_allRoots
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ allRoots n) :
    θ ∈ negRoots n ↔ inner ℝ (rhoVec n) θ < 0 :=
  ⟨inner_rhoVec_neg_of_mem_negRoots, fun hneg ↦
    (Finset.mem_union.mp hθ).resolve_left fun hp ↦
      lt_asymm (inner_rhoVec_pos_of_mem_posRoots hp) hneg⟩

/-- The root-inversion length $L(w) = |w(\Psi^+) \cap \Psi^-|$ of `w : SignedPerm n`. -/
@[expose] def rootLength {n : ℕ} (w : SignedPerm n) : ℕ :=
  ((posRoots n).image (toEuclideanLin n w) ∩ negRoots n).card

lemma rootLength_def (w : SignedPerm n) :
    rootLength w = ((posRoots n).image (toEuclideanLin n w) ∩ negRoots n).card := rfl

/-- Filter formulation $L(w) = |\{\gamma \in \Psi^+ : w(\gamma) \in \Psi^-\}|$ of `rootLength`. -/
theorem rootLength_eq_card_filter (w : SignedPerm n) :
    rootLength w = ((posRoots n).filter fun γ ↦ toEuclideanLin n w γ ∈ negRoots n).card := by
  have heq : (posRoots n).image (toEuclideanLin n w) ∩ negRoots n =
      ((posRoots n).filter fun γ ↦ toEuclideanLin n w γ ∈ negRoots n).image
        (toEuclideanLin n w) := by
    ext β; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨γ, hγ, rfl⟩, hn⟩; exact ⟨γ, ⟨hγ, hn⟩, rfl⟩
    · rintro ⟨γ, ⟨hγ, hn⟩, rfl⟩; exact ⟨⟨γ, hγ, rfl⟩, hn⟩
  rw [rootLength_def, heq, Finset.card_image_of_injective _ (toEuclideanLin n w).injective]

/-- `stdBasis l` is sent to `negRoots n` by `w` if and only if `w.signedVal l < 0`. -/
theorem toEuclideanLin_stdBasis_mem_negRoots_iff (w : SignedPerm n) (l : Fin n) :
    toEuclideanLin n w (stdBasis l) ∈ negRoots n ↔ w.signedVal l < 0 := by
  have hall : toEuclideanLin n w (stdBasis l) ∈ allRoots n :=
    (toEuclideanLin_mem_allRoots_iff w _).mpr
      (Finset.subset_union_left (mem_posRoots_iff.mpr (Or.inl ⟨l, rfl⟩)))
  rw [mem_negRoots_iff_inner_rhoVec_neg_of_mem_allRoots hall, inner_rhoVec_toEuclideanLin_stdBasis]
  exact_mod_cast Iff.rfl

/-- `stdBasis j - stdBasis i` (`i < j`) is sent to `negRoots n` by `w` iff
`w.signedVal j < w.signedVal i`. -/
theorem toEuclideanLin_sub_mem_negRoots_iff (w : SignedPerm n) {i j : Fin n} (hij : i < j) :
    toEuclideanLin n w (stdBasis j - stdBasis i) ∈ negRoots n ↔ w.signedVal j < w.signedVal i := by
  have hall : toEuclideanLin n w (stdBasis j - stdBasis i) ∈ allRoots n :=
    (toEuclideanLin_mem_allRoots_iff w _).mpr
      (Finset.subset_union_left (mem_posRoots_iff.mpr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))))
  rw [mem_negRoots_iff_inner_rhoVec_neg_of_mem_allRoots hall, map_sub, inner_sub_right,
    inner_rhoVec_toEuclideanLin_stdBasis, inner_rhoVec_toEuclideanLin_stdBasis, sub_neg]
  exact_mod_cast Iff.rfl

/-- `stdBasis j + stdBasis i` (`i < j`) is sent to `negRoots n` by `w` iff
`w.signedVal i + w.signedVal j < 0`. -/
theorem toEuclideanLin_add_mem_negRoots_iff (w : SignedPerm n) {i j : Fin n} (hij : i < j) :
    toEuclideanLin n w (stdBasis j + stdBasis i) ∈ negRoots n ↔
      w.signedVal i + w.signedVal j < 0 := by
  have hall : toEuclideanLin n w (stdBasis j + stdBasis i) ∈ allRoots n :=
    (toEuclideanLin_mem_allRoots_iff w _).mpr
      (Finset.subset_union_left (mem_posRoots_iff.mpr (Or.inr (Or.inr ⟨i, j, hij, rfl⟩))))
  rw [mem_negRoots_iff_inner_rhoVec_neg_of_mem_allRoots hall, map_add, inner_add_right,
    inner_rhoVec_toEuclideanLin_stdBasis, inner_rhoVec_toEuclideanLin_stdBasis, add_comm]
  exact_mod_cast Iff.rfl

/-- Combinatorial formula expressing `rootLength w` as the sum of negative entries, inversions
`w.signedVal j < w.signedVal i` (`i < j`), and negative-sum pairs
`w.signedVal i + w.signedVal j < 0` (`i < j`). -/
theorem rootLength_eq_combinatorial (w : SignedPerm n) :
    rootLength w =
      (Finset.univ.filter fun l : Fin n ↦ w.signedVal l < 0).card +
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1).card +
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0).card := by
  rw [rootLength_eq_card_filter, posRoots_eq_image_rootOfPair, Finset.filter_image,
    Finset.card_image_of_injective _ (rootOfPair_injective n)]
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ toEuclideanLin n w (rootOfPair p) ∈ negRoots n
  have hpart : S = (S.filter fun p ↦ p.1 = p.2) ∪ (S.filter fun p ↦ p.1 < p.2) ∪
      (S.filter fun p ↦ p.2 < p.1) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hp ↦ by
      rcases lt_trichotomy p.1 p.2 with h1 | h2 | h3
      · exact Or.inl (Or.inr ⟨hp, h1⟩)
      · exact Or.inl (Or.inl ⟨hp, h2⟩)
      · exact Or.inr ⟨hp, h3⟩,
      fun h ↦ by rcases h with (⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩ <;> exact hp⟩
  have hd12 : Disjoint (S.filter fun p ↦ p.1 = p.2) (S.filter fun p ↦ p.1 < p.2) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_filter.mp h2).2.ne (Finset.mem_filter.mp h1).2
  have hd123 : Disjoint ((S.filter fun p ↦ p.1 = p.2) ∪ (S.filter fun p ↦ p.1 < p.2))
      (S.filter fun p ↦ p.2 < p.1) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_filter.mp h2).2.ne' (Finset.mem_filter.mp h1).2,
        Finset.disjoint_left.mpr fun _ h1 h2 ↦
          lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2⟩
  have hc1 : (S.filter fun p ↦ p.1 = p.2).card =
      (Finset.univ.filter fun l : Fin n ↦ w.signedVal l < 0).card := by
    have himg : S.filter (fun p ↦ p.1 = p.2) =
        (Finset.univ.filter fun l : Fin n ↦ w.signedVal l < 0).image (fun l ↦ (l, l)) := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hp, rfl⟩
        have hrop : rootOfPair (a, a) = stdBasis a := by simp [rootOfPair]
        rw [hrop, toEuclideanLin_stdBasis_mem_negRoots_iff] at hp
        exact ⟨a, hp, rfl⟩
      · rintro ⟨l, hl, h⟩; cases h
        have hrop : rootOfPair (a, a) = stdBasis a := by simp [rootOfPair]
        rw [hrop, toEuclideanLin_stdBasis_mem_negRoots_iff]
        exact ⟨hl, rfl⟩
    rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1]
  have hc2 : (S.filter fun p ↦ p.1 < p.2).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1).card := by
    congr 1; ext ⟨a, b⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hp, hab⟩
      have hrop : rootOfPair (a, b) = stdBasis b - stdBasis a := by simp [rootOfPair, hab.ne, hab]
      rw [hrop, toEuclideanLin_sub_mem_negRoots_iff w hab] at hp
      exact ⟨hab, hp⟩
    · rintro ⟨hab, hw⟩
      have hrop : rootOfPair (a, b) = stdBasis b - stdBasis a := by simp [rootOfPair, hab.ne, hab]
      rw [hrop, toEuclideanLin_sub_mem_negRoots_iff w hab]
      exact ⟨hw, hab⟩
  have hc3 : (S.filter fun p ↦ p.2 < p.1).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0).card := by
    have himg : S.filter (fun p ↦ p.2 < p.1) =
        (Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0).image Prod.swap := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
      constructor
      · rintro ⟨hp, hba⟩
        have hrop : rootOfPair (a, b) = stdBasis a + stdBasis b := by
          simp [rootOfPair, hba.ne', not_lt_of_gt hba]
        rw [hrop, toEuclideanLin_add_mem_negRoots_iff w hba] at hp
        exact ⟨b, a, ⟨hba, hp⟩, rfl⟩
      · rintro ⟨i, j, ⟨hij, hw⟩, h⟩; cases h
        have hrop : rootOfPair (j, i) = stdBasis j + stdBasis i := by
          simp [rootOfPair, hij.ne', not_lt_of_gt hij]
        rw [hrop, toEuclideanLin_add_mem_negRoots_iff w hij]
        exact ⟨hw, hij⟩
    rw [himg, Finset.card_image_of_injective _ Prod.swap_injective]
  change S.card = _
  rw [hpart, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, hc1, hc2, hc3]

/-- The root-inversion length `rootLength w` equals the intrinsic type-$B$ inversion count
`w.invCount`. -/
theorem rootLength_eq_invCount (w : SignedPerm n) : rootLength w = w.invCount := by
  rw [rootLength_eq_combinatorial, invCount_def]
  have hdiag : (Finset.univ.filter fun l : Fin n ↦ w.signedVal l < 0).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 = p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0).card := by
    have himg : (Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 = p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0) =
        (Finset.univ.filter fun l : Fin n ↦ w.signedVal l < 0).image (fun l ↦ (l, l)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨a, by omega, rfl⟩
      · rintro ⟨l, hl, h⟩; cases h; exact ⟨rfl, by omega⟩
    rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1]
  have hunion : (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 ≤ p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0) =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 = p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0) ∪
        (Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun ⟨hle, hw⟩ ↦ (eq_or_lt_of_le hle).imp (fun h ↦ ⟨h, hw⟩) (fun h ↦ ⟨h, hw⟩),
      fun h ↦ h.elim (fun ⟨heq, hw⟩ ↦ ⟨heq.le, hw⟩) (fun ⟨hlt, hw⟩ ↦ ⟨hlt.le, hw⟩)⟩
  have hdisj : Disjoint
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 = p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0)
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦
      (Finset.mem_filter.mp h2).2.1.ne (Finset.mem_filter.mp h1).2.1
  rw [hunion, Finset.card_union_of_disjoint hdisj, hdiag]
  omega

end EuclideanRepresentationAndRoots

section SimpleRootsExchangeAndLongest

variable {n : ℕ}

/-- The `k`-th simple root $\alpha_k \in \Psi^+$ associated to `simpleGen k`: `stdBasis 0` ($e_0$)
for `k = 0`, and `stdBasis k - stdBasis (k - 1)` ($e_k - e_{k-1}$) for `k ≥ 1`. -/
@[expose] def simpleRoot {n : ℕ} (k : Fin n) : EuclideanSpace ℝ (Fin n) :=
  if hk : k.val = 0 then stdBasis ⟨0, Nat.zero_lt_of_lt k.isLt⟩
  else stdBasis k - stdBasis ⟨k.val - 1, by omega⟩

lemma simpleRoot_def (k : Fin n) :
    simpleRoot k =
      if hk : k.val = 0 then stdBasis ⟨0, Nat.zero_lt_of_lt k.isLt⟩
      else stdBasis k - stdBasis ⟨k.val - 1, by omega⟩ := rfl

/-- At index `0`, `simpleRoot` is `stdBasis 0`. -/
theorem simpleRoot_zero (hn : 0 < n) : simpleRoot ⟨0, hn⟩ = stdBasis ⟨0, hn⟩ := by
  simp [simpleRoot_def]

/-- At index `i + 1`, `simpleRoot` is `stdBasis (i + 1) - stdBasis i`. -/
theorem simpleRoot_succ (i : Fin (n - 1)) :
    simpleRoot (n := n) ⟨i.val + 1, by omega⟩ =
      stdBasis ⟨i.val + 1, by omega⟩ - stdBasis ⟨i.val, by omega⟩ := by
  simp [simpleRoot_def]

/-- Every simple root `simpleRoot k` belongs to `posRoots n`. -/
theorem simpleRoot_mem_posRoots (k : Fin n) : simpleRoot k ∈ posRoots n := by
  rw [simpleRoot_def]; split_ifs with hk
  · exact mem_posRoots_iff.mpr (Or.inl ⟨⟨0, Nat.zero_lt_of_lt k.isLt⟩, rfl⟩)
  · exact mem_posRoots_iff.mpr
      (Or.inr (Or.inl ⟨⟨k.val - 1, by omega⟩, k, by simp [Fin.lt_def]; omega, rfl⟩))

/-- Each simple generator `simpleGen k` acts as the orthogonal reflection across
`(simpleRoot k)ᗮ`. -/
theorem toEuclideanLin_simpleGen_eq_reflection (k : Fin n) :
    toEuclideanLin n (simpleGen k) = (ℝ ∙ simpleRoot k)ᗮ.reflection := by
  rw [simpleGen_def, simpleRoot_def]; split_ifs with hk
  · exact toEuclideanLin_signFlip_eq_reflection ⟨0, Nat.zero_lt_of_lt k.isLt⟩
  · have hmk : (⟨(⟨k.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin n) = k := by
      ext; simp; omega
    simpa [hmk] using toEuclideanLin_adjTransp_eq_reflection (n := n) ⟨k.val - 1, by omega⟩

/-- Each simple generator `simpleGen k` negates its associated simple root `simpleRoot k`. -/
@[simp] theorem toEuclideanLin_simpleGen_simpleRoot (k : Fin n) :
    toEuclideanLin n (simpleGen k) (simpleRoot k) = -simpleRoot k := by
  rw [toEuclideanLin_simpleGen_eq_reflection,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg]

private lemma signedVal_adjTransp_pred {k : Fin n} (hk : k.val ≠ 0) (m : Fin n) :
    (adjTransp (n := n) ⟨k.val - 1, by omega⟩).signedVal m =
      if m.val = k.val - 1 then (k.val : ℤ) + 1
      else if m.val = k.val then (k.val : ℤ)
      else (m.val : ℤ) + 1 := by
  rw [adjTransp_def, signedVal_permEmbedHom]
  set a : Fin n := ⟨k.val - 1, by omega⟩
  set b : Fin n := ⟨(⟨k.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩
  have hb : b.val = k.val := by simp [b]; omega
  by_cases hma : m = a
  · subst hma; simp [a, b, Equiv.swap_apply_left]; omega
  · by_cases hmb : m = b
    · subst hmb; simp [a, hb, Equiv.swap_apply_right]; omega
    · have h1 : m.val ≠ k.val - 1 := fun h ↦ hma (Fin.ext h)
      have h2 : m.val ≠ k.val := fun h ↦ hmb (Fin.ext (h.trans hb.symm))
      simp [h1, h2, Equiv.swap_apply_of_ne_of_ne hma hmb]

private lemma toEuclideanLin_simpleGen_mem_posRoots_of_ne (k : Fin n)
    {γ : EuclideanSpace ℝ (Fin n)} (hγ : γ ∈ posRoots n) (hne : γ ≠ simpleRoot k) :
    toEuclideanLin n (simpleGen k) γ ∈ posRoots n := by
  have hall : toEuclideanLin n (simpleGen k) γ ∈ allRoots n :=
    (toEuclideanLin_mem_allRoots_iff _ _).mpr (Finset.subset_union_left hγ)
  refine (Finset.mem_union.mp hall).resolve_right fun hneg ↦ ?_
  have hn0 : 0 < n := Nat.zero_lt_of_lt k.isLt
  by_cases hk0 : k.val = 0
  · have hkeq : k = ⟨0, hn0⟩ := Fin.ext hk0
    subst hkeq
    rw [simpleGen_zero hn0] at hneg
    rw [simpleRoot_zero hn0] at hne
    rcases mem_posRoots_iff.mp hγ with ⟨l, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · rw [toEuclideanLin_stdBasis_mem_negRoots_iff, signedVal_signFlip] at hneg
      have hl : l ≠ ⟨0, hn0⟩ := fun h ↦ hne (congrArg stdBasis h)
      simp [hl] at hneg; omega
    · rw [toEuclideanLin_sub_mem_negRoots_iff _ hij, signedVal_signFlip, signedVal_signFlip] at hneg
      have hij' : i.val < j.val := hij
      have hj : j ≠ ⟨0, hn0⟩ := by simp [Fin.ext_iff]; omega
      by_cases hi : i = ⟨0, hn0⟩ <;> simp [hj, hi] at hneg <;> omega
    · rw [toEuclideanLin_add_mem_negRoots_iff _ hij, signedVal_signFlip, signedVal_signFlip] at hneg
      have hij' : i.val < j.val := hij
      have hj : j ≠ ⟨0, hn0⟩ := by simp [Fin.ext_iff]; omega
      by_cases hi : i = ⟨0, hn0⟩ <;> simp_all [Fin.ext_iff] <;> omega
  · have hsg : simpleGen k = adjTransp ⟨k.val - 1, by omega⟩ := by simp [simpleGen_def, hk0]
    have hsr : simpleRoot k = stdBasis k - stdBasis ⟨k.val - 1, by omega⟩ := by
      simp [simpleRoot_def, hk0]
    rw [hsg] at hneg; rw [hsr] at hne
    rcases mem_posRoots_iff.mp hγ with ⟨l, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · rw [toEuclideanLin_stdBasis_mem_negRoots_iff, adjTransp_def, signedVal_permEmbedHom] at hneg
      omega
    · rw [toEuclideanLin_sub_mem_negRoots_iff _ hij, signedVal_adjTransp_pred hk0,
        signedVal_adjTransp_pred hk0] at hneg
      have hij' : i.val < j.val := hij
      have hpair : ¬ (i.val = k.val - 1 ∧ j.val = k.val) := fun ⟨h1, h2⟩ ↦
        hne (by rw [show j = k from Fin.ext h2, show i = ⟨k.val - 1, by omega⟩ from Fin.ext h1])
      split_ifs at hneg <;> omega
    · rw [toEuclideanLin_add_mem_negRoots_iff _ hij, adjTransp_def, signedVal_permEmbedHom,
        signedVal_permEmbedHom] at hneg
      omega

/-- Each simple generator `simpleGen k` permutes `(posRoots n).erase (simpleRoot k)` bijectively
onto itself. -/
theorem image_toEuclideanLin_simpleGen_erase (k : Fin n) :
    ((posRoots n).erase (simpleRoot k)).image (toEuclideanLin n (simpleGen k)) =
      (posRoots n).erase (simpleRoot k) := by
  have hmaps : ∀ {γ : EuclideanSpace ℝ (Fin n)}, γ ∈ (posRoots n).erase (simpleRoot k) →
      toEuclideanLin n (simpleGen k) γ ∈ (posRoots n).erase (simpleRoot k) := by
    intro γ hγ
    rcases Finset.mem_erase.mp hγ with ⟨hne, hp⟩
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, toEuclideanLin_simpleGen_mem_posRoots_of_ne k hp hne⟩
    have hinv : toEuclideanLin n (simpleGen k) (toEuclideanLin n (simpleGen k) γ) = γ := by
      simpa using toEuclideanLin_inv_apply (simpleGen k) γ
    rw [heq, toEuclideanLin_simpleGen_simpleRoot] at hinv
    exact Finset.disjoint_left.mp (disjoint_posRoots_negRoots n) hp
      (hinv ▸ neg_mem_negRoots_iff.mpr (simpleRoot_mem_posRoots k))
  ext β; simp only [Finset.mem_image]
  refine ⟨fun ⟨γ, hγ, h⟩ ↦ h ▸ hmaps hγ, fun hβ ↦ ⟨toEuclideanLin n (simpleGen k) β, hmaps hβ, ?_⟩⟩
  simpa using toEuclideanLin_inv_apply (simpleGen k) β

private lemma card_erase_filter_mul_simpleGen (w : SignedPerm n) (k : Fin n) :
    (((posRoots n).erase (simpleRoot k)).filter fun γ ↦
        toEuclideanLin n (w * simpleGen k) γ ∈ negRoots n).card =
      (((posRoots n).erase (simpleRoot k)).filter fun γ ↦
        toEuclideanLin n w γ ∈ negRoots n).card := by
  have himg : (((posRoots n).erase (simpleRoot k)).image (toEuclideanLin n (simpleGen k))).filter
        (fun β ↦ toEuclideanLin n w β ∈ negRoots n) =
      (((posRoots n).erase (simpleRoot k)).filter fun γ ↦
        toEuclideanLin n (w * simpleGen k) γ ∈ negRoots n).image
          (toEuclideanLin n (simpleGen k)) := by
    rw [Finset.filter_image]
    congr 1; refine Finset.filter_congr fun γ _ ↦ ?_
    simp [map_mul, LinearIsometryEquiv.coe_mul]
  rw [image_toEuclideanLin_simpleGen_erase k] at himg
  rw [himg, Finset.card_image_of_injective _ (toEuclideanLin n (simpleGen k)).injective]

private lemma rootLength_split_simpleRoot (u : SignedPerm n) (k : Fin n) :
    rootLength u =
      (if toEuclideanLin n u (simpleRoot k) ∈ negRoots n then 1 else 0) +
      (((posRoots n).erase (simpleRoot k)).filter fun γ ↦
        toEuclideanLin n u γ ∈ negRoots n).card := by
  conv_lhs => rw [rootLength_eq_card_filter, ← Finset.insert_erase (simpleRoot_mem_posRoots k)]
  rw [Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp), add_comm]
  · simp

/-- **Simple-root step law (upward case)**: if $w(\alpha_k) \in \Psi^+$, then
`rootLength (w * simpleGen k) = rootLength w + 1`. -/
theorem rootLength_mul_simpleGen_of_mem_posRoots {w : SignedPerm n} {k : Fin n}
    (h : toEuclideanLin n w (simpleRoot k) ∈ posRoots n) :
    rootLength (w * simpleGen k) = rootLength w + 1 := by
  have hws : toEuclideanLin n (w * simpleGen k) (simpleRoot k) ∈ negRoots n := by
    simpa [map_mul] using h
  have hwnot : toEuclideanLin n w (simpleRoot k) ∉ negRoots n :=
    Finset.disjoint_left.mp (disjoint_posRoots_negRoots n) h
  rw [rootLength_split_simpleRoot (w * simpleGen k) k, rootLength_split_simpleRoot w k,
    card_erase_filter_mul_simpleGen]
  simp only [hws, hwnot, ↓reduceIte]; omega

/-- **Simple-root step law (downward case)**: if $w(\alpha_k) \in \Psi^-$, then
`rootLength (w * simpleGen k) + 1 = rootLength w`. -/
theorem rootLength_mul_simpleGen_of_mem_negRoots {w : SignedPerm n} {k : Fin n}
    (h : toEuclideanLin n w (simpleRoot k) ∈ negRoots n) :
    rootLength (w * simpleGen k) + 1 = rootLength w := by
  have hws : toEuclideanLin n (w * simpleGen k) (simpleRoot k) ∉ negRoots n := by
    simpa [map_mul] using Finset.disjoint_right.mp (disjoint_posRoots_negRoots n) h
  rw [rootLength_split_simpleRoot (w * simpleGen k) k, rootLength_split_simpleRoot w k,
    card_erase_filter_mul_simpleGen]
  simp only [hws, h, ↓reduceIte]; omega

/-- Subtraction corollary of `rootLength_mul_simpleGen_of_mem_negRoots`. -/
theorem rootLength_mul_simpleGen_eq_sub_one_of_mem_negRoots {w : SignedPerm n} {k : Fin n}
    (h : toEuclideanLin n w (simpleRoot k) ∈ negRoots n) :
    rootLength (w * simpleGen k) = rootLength w - 1 := by
  have := rootLength_mul_simpleGen_of_mem_negRoots h; omega

private lemma rootLength_mul_simpleGen_le_add_one (w : SignedPerm n) (k : Fin n) :
    rootLength (w * simpleGen k) ≤ rootLength w + 1 := by
  rcases Finset.mem_union.mp ((toEuclideanLin_mem_allRoots_iff w _).mpr
      (Finset.subset_union_left (simpleRoot_mem_posRoots k))) with hp | hn
  · rw [rootLength_mul_simpleGen_of_mem_posRoots hp]
  · have := rootLength_mul_simpleGen_of_mem_negRoots hn; omega

private lemma rootLength_mul_simpleGen_lt_iff {w : SignedPerm n} {k : Fin n} :
    rootLength (w * simpleGen k) < rootLength w ↔
      toEuclideanLin n w (simpleRoot k) ∈ negRoots n := by
  have hall := Finset.mem_union.mp ((toEuclideanLin_mem_allRoots_iff w _).mpr
    (Finset.subset_union_left (simpleRoot_mem_posRoots k)))
  refine ⟨fun hlt ↦ hall.resolve_left fun hp ↦ ?_, fun hn ↦ ?_⟩
  · have := rootLength_mul_simpleGen_of_mem_posRoots hp; omega
  · have := rootLength_mul_simpleGen_of_mem_negRoots hn; omega

/-- The identity signed permutation has root-inversion length `0`. -/
@[simp] theorem rootLength_one (n : ℕ) : rootLength (1 : SignedPerm n) = 0 := by
  rw [rootLength_eq_invCount, invCount_one]

/-- A signed permutation has root-inversion length `0` if and only if it is `1`. -/
@[simp] theorem rootLength_eq_zero_iff {w : SignedPerm n} : rootLength w = 0 ↔ w = 1 := by
  rw [rootLength_eq_invCount, invCount_eq_zero_iff]

/-- Every non-identity signed permutation `w ≠ 1` admits a simple generator reducing `rootLength`
by `1`. -/
theorem exists_simpleGen_rootLength_lt_of_ne_one {w : SignedPerm n} (hw : w ≠ 1) :
    ∃ k : Fin n, rootLength (w * simpleGen k) + 1 = rootLength w := by
  suffices ∃ k : Fin n, toEuclideanLin n w (simpleRoot k) ∈ negRoots n from
    let ⟨k, hk⟩ := this; ⟨k, rootLength_mul_simpleGen_of_mem_negRoots hk⟩
  by_contra! hall
  refine hw ((invCount_eq_zero_iff w).mp ?_)
  have hadj : ∀ (m : ℕ) (hm : m + 1 < n),
      w.signedVal ⟨m, by omega⟩ ≤ w.signedVal ⟨m + 1, hm⟩ := fun m hm ↦ by
    have hnot := hall ⟨m + 1, hm⟩
    have hij : (⟨m, by omega⟩ : Fin n) < ⟨m + 1, hm⟩ := by simp [Fin.lt_def]
    have hsr : simpleRoot (⟨m + 1, hm⟩ : Fin n) =
        stdBasis ⟨m + 1, hm⟩ - stdBasis ⟨m, by omega⟩ := by simp [simpleRoot_def]
    rw [hsr, toEuclideanLin_sub_mem_negRoots_iff w hij] at hnot; omega
  have hmono : ∀ {a b : ℕ} (ha : a < n) (hb : b < n), a ≤ b →
      w.signedVal ⟨a, ha⟩ ≤ w.signedVal ⟨b, hb⟩ := by
    intro a b ha hb hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => rfl
    | succ d ih =>
      exact (ih (by omega) (Nat.le_add_right _ _)).trans (hadj (a + d) hb)
  have hpos : ∀ k : Fin n, 0 < w.signedVal k := fun k ↦ by
    have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
    have hnot := hall ⟨0, hn⟩
    rw [simpleRoot_zero hn, toEuclideanLin_stdBasis_mem_negRoots_iff] at hnot
    have hnz := w.signedVal_ne_zero ⟨0, hn⟩
    have hle := hmono hn k.isLt (Nat.zero_le k.val)
    rw [Fin.eta] at hle
    omega
  have h1 : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1).card = 0 :=
    Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun p _ ⟨hlt, hp⟩ ↦
      not_lt.mpr (hmono p.1.isLt p.2.isLt (le_of_lt hlt)) hp
  have h2 : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 ≤ p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0).card = 0 :=
    Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun p _ ⟨_, hp⟩ ↦
      by have := hpos p.1; have := hpos p.2; omega
  rw [invCount_def, h1, h2]

/-- Every `w : SignedPerm n` is a product of `rootLength w` simple generators. -/
theorem exists_word_length_eq_rootLength (w : SignedPerm n) :
    ∃ ω : List (Fin n), (ω.map simpleGen).prod = w ∧ ω.length = rootLength w := by
  suffices ∀ m : ℕ, ∀ u : SignedPerm n, rootLength u = m →
      ∃ ω : List (Fin n), (ω.map simpleGen).prod = u ∧ ω.length = m from
    this (rootLength w) w rfl
  intro m; induction m with
  | zero =>
    intro u hu; rw [rootLength_eq_zero_iff.mp hu]; exact ⟨[], by simp, rfl⟩
  | succ m ih =>
    intro u hu
    have hu1 : u ≠ 1 := by rintro rfl; simp at hu
    rcases exists_simpleGen_rootLength_lt_of_ne_one hu1 with ⟨k, hk⟩
    rcases ih (u * simpleGen k) (by omega) with ⟨ω', hprod, hlen⟩
    refine ⟨ω' ++ [k], ?_, by simp [hlen]⟩
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hprod,
      mul_assoc, simpleGen_mul_self, mul_one]

/-- The root-inversion length of any word in `simpleGen` is at most the word length. -/
theorem rootLength_listProd_le (ω : List (Fin n)) :
    rootLength ((ω.map (simpleGen (n := n))).prod) ≤ ω.length := by
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton init k ih =>
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      List.length_append, List.length_singleton]
    exact (rootLength_mul_simpleGen_le_add_one _ k).trans (Nat.add_le_add_right ih 1)

private lemma map_orthogonal_singleton
    (f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (α : EuclideanSpace ℝ (Fin n)) :
    ((ℝ ∙ α)ᗮ).map (f.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (ℝ ∙ (f α))ᗮ := by
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
    Submodule.mem_orthogonal_singleton_iff_inner_left]
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [f.inner_map_map, hx]
  · intro hy; exact ⟨f.symm y, by rw [← f.inner_map_map, f.apply_symm_apply, hy],
      f.apply_symm_apply y⟩

private lemma reflection_congr {K₁ K₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (h : K₁ = K₂) :
    K₁.reflection = K₂.reflection := by subst h; rfl

/-- **Exchange condition** for `(SignedPerm n, simpleGenerators n)`: if right-multiplying the
product of `ω : List (Fin n)` by `simpleGen k` strictly decreases `rootLength`, then deleting a
single letter at some index `r < ω.length` yields `(ω.map simpleGen).prod * simpleGen k`. -/
theorem exists_eraseIdx_of_rootLength_mul_simpleGen_lt {ω : List (Fin n)} {k : Fin n}
    (h : rootLength ((ω.map simpleGen).prod * simpleGen k) <
      rootLength ((ω.map simpleGen).prod)) :
    ∃ r : ℕ, r < ω.length ∧
      (ω.map simpleGen).prod * simpleGen k = ((ω.eraseIdx r).map simpleGen).prod := by
  induction ω with
  | nil =>
    simp only [List.map_nil, List.prod_nil, rootLength_one] at h
    exact absurd h (Nat.not_lt_zero _)
  | cons j tl ih =>
    let u := (tl.map simpleGen).prod
    have hw : ((j :: tl).map simpleGen).prod = simpleGen j * u := by simp [u]
    have hneg : toEuclideanLin n (simpleGen j * u) (simpleRoot k) ∈ negRoots n :=
      rootLength_mul_simpleGen_lt_iff.mp (hw ▸ h)
    rcases Finset.mem_union.mp ((toEuclideanLin_mem_allRoots_iff u _).mpr
        (Finset.subset_union_left (simpleRoot_mem_posRoots k))) with hupos | huneg
    · have hueq : toEuclideanLin n u (simpleRoot k) = simpleRoot j := by
        by_contra hne
        have hp := toEuclideanLin_simpleGen_mem_posRoots_of_ne j hupos hne
        rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply] at hneg
        exact Finset.disjoint_left.mp (disjoint_posRoots_negRoots n) hp hneg
      have hrefl : toEuclideanLin n (simpleGen j) =
          toEuclideanLin n (u * simpleGen k * u⁻¹) := by
        rw [toEuclideanLin_simpleGen_eq_reflection j, ← hueq,
          reflection_congr (map_orthogonal_singleton (toEuclideanLin n u) (simpleRoot k)).symm,
          Submodule.reflection_map, ← toEuclideanLin_simpleGen_eq_reflection k,
          map_mul, map_mul, map_inv]
        rfl
      have hconj : simpleGen j = u * simpleGen k * u⁻¹ := toEuclideanLin_injective n hrefl
      have hcomm : u * simpleGen k = simpleGen j * u := by
        calc u * simpleGen k = (u * simpleGen k * u⁻¹) * u := by group
          _ = simpleGen j * u := by rw [← hconj]
      refine ⟨0, Nat.zero_lt_succ _, ?_⟩
      rw [hw, mul_assoc, hcomm, ← mul_assoc, simpleGen_mul_self, one_mul, List.eraseIdx_zero,
        List.tail_cons]
    · rcases ih (rootLength_mul_simpleGen_lt_iff.mpr huneg) with ⟨r', hr', heq⟩
      refine ⟨r' + 1, Nat.succ_lt_succ hr', ?_⟩
      rw [hw, mul_assoc, heq, List.eraseIdx_cons_succ, List.map_cons, List.prod_cons]

/-- On `EuclideanSpace ℝ (Fin n)`, `longestElem n` acts as `-id`. -/
@[simp] theorem toEuclideanLin_longestElem (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    toEuclideanLin n (longestElem n) x = -x := by
  have heq : toEuclideanLin n (longestElem n) = LinearIsometryEquiv.neg ℝ :=
    linearIsometryEquiv_ext_stdBasis fun k ↦ by simp
  rw [heq]; rfl

/-- `longestElem n` has root-inversion length `n ^ 2`. -/
@[simp] theorem rootLength_longestElem (n : ℕ) : rootLength (longestElem n) = n ^ 2 := by
  rw [rootLength_eq_invCount, longestElem, invCount_longestElement]

/-- Right-multiplying `u` by `longestElem n` complements its root-inversion set:
`rootLength (u * longestElem n) + rootLength u = rootLength (longestElem n)`. -/
theorem rootLength_mul_longestElem_add (u : SignedPerm n) :
    rootLength (u * longestElem n) + rootLength u = rootLength (longestElem n) := by
  have hle := u.invCount_le_sq
  rw [rootLength_eq_invCount, rootLength_eq_invCount, rootLength_longestElem, longestElem,
    ← longestElement_mul_comm u, invCount_longestElement_mul]
  omega

/-- Every signed permutation `w : SignedPerm n` satisfies `rootLength w ≤ n ^ 2`. -/
theorem rootLength_le_sq (w : SignedPerm n) : rootLength w ≤ n ^ 2 := by
  rw [rootLength_eq_invCount]; exact w.invCount_le_sq

/-- `rootLength w = n ^ 2` if and only if `w = longestElem n`. -/
theorem rootLength_eq_sq_iff {w : SignedPerm n} :
    rootLength w = n ^ 2 ↔ w = longestElem n := by
  rw [rootLength_eq_invCount, longestElem]
  exact ⟨eq_longestElement_of_invCount_eq_sq, fun h ↦ h ▸ invCount_longestElement n⟩

/-- Concrete `SignedPerm 3` benchmark witnesses for `rootLength`: `L(t_0) = 1`, `L(t_2) = 5`,
`L(ϱ_{0,2}) = 6` (full signed reversal `(-3, -2, -1)`), and `L(w_0) = 9` (`(-1, -2, -3)`). -/
theorem rootLength_finThree_examples :
    rootLength (signFlip (0 : Fin 3)) = 1 ∧
      rootLength (signFlip (2 : Fin 3)) = 5 ∧
      rootLength (signedRevRange (0 : Fin 3) 2) = 6 ∧
      rootLength (longestElem 3) = 9 := by
  refine ⟨?_, ?_, ?_, rootLength_longestElem 3⟩ <;>
    (rw [rootLength_eq_combinatorial]; decide)

end SimpleRootsExchangeAndLongest

end EuclideanRootsAndCoxeter

end SignedPerm

module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Noncommutative Symmetric Functions (`NSym`): Basic Definitions and Forgetful Homomorphism

Foundational ring of noncommutative symmetric functions `NSym R` over any semiring $R$, modeled
canonically as `MonoidAlgebra R (FreeMonoid ℕ+)`.

## Main declarations

- `NSym`: the ring of noncommutative symmetric functions `MonoidAlgebra R (FreeMonoid ℕ+)`.
- Strong compositions and flattening: `NSym.compWeight`, `NSym.compsOfWeight`,
  `NSym.mem_compsOfWeight_iff`, `NSym.compsOfWeight_zero`, `NSym.compsOfWeight_succ`,
  `NSym.card_compsOfWeight`, `NSym.flattenIntList`, `NSym.flattenIntSeq`,
  `NSym.compWeight_flattenIntList`, `NSym.compWeight_flattenIntSeq`.
- Complete homogeneous basis and generators: `NSym.HBasis`, `NSym.HBasis_nil`, `NSym.HBasis_mul`,
  `NSym.HBasis_prod`, `NSym.coeffH`, `NSym.coeffH_HBasis`, `NSym.ext_coeffH`,
  `NSym.eq_sum_coeffH_smul_HBasis`, `NSym.basisH`, `NSym.HGen`, `NSym.HList`, `NSym.HSeq`,
  `NSym.HList_eq_HBasis_flattenIntList`, `NSym.HSeq_eq_HBasis_flattenIntSeq`, `NSym.coeffH_HSeq`.
- Universal property, base change, and forgetful homomorphism: `NSym.map`, `NSym.lift`,
  `NSym.forgetToMvPoly`, `NSym.forgetToMvPoly_HBasis`, `NSym.forgetToMvPoly_HGen`,
  `NSym.forgetToMvPoly_HSeq`, `NSym.forgetToMvPoly_isSymmetric`, `NSym.map_forgetToMvPoly`.
- Non-degeneracy witnesses: `NSym.HBasis_one_two_ne_two_one`, `NSym.not_commute_HGen_one_two`,
  `NSym.forgetToMvPoly_HBasis_one_two_eq_two_one`, `NSym.not_injective_forgetToMvPoly`.
-/

@[expose] public section

/-- The ring of noncommutative symmetric functions over a semiring `R`, realized as the monoid
algebra `MonoidAlgebra R (FreeMonoid ℕ+)` freely generated as an associative unital `R`-algebra by
noncommuting complete homogeneous generators $H_1, H_2, \dots$. -/
abbrev NSym (R : Type*) [Semiring R] := MonoidAlgebra R (FreeMonoid ℕ+)

namespace NSym

/-! ### Strong Compositions and Flattening -/

section Compositions

/-- The weight $|\alpha| = \sum_i \alpha_i$ of a strong composition
$\alpha \in \mathrm{List}\,\mathbb{N}_+$. -/
def compWeight (α : List ℕ+) : ℕ := (α.map PNat.val).sum

/-- Definitional expansion of `NSym.compWeight`. -/
theorem compWeight_def (α : List ℕ+) : compWeight α = (α.map PNat.val).sum := rfl

@[simp] theorem compWeight_nil : compWeight [] = 0 := rfl

@[simp] theorem compWeight_cons (a : ℕ+) (α : List ℕ+) :
    compWeight (a :: α) = (a : ℕ) + compWeight α := rfl

theorem compWeight_singleton (a : ℕ+) : compWeight [a] = (a : ℕ) := by simp [compWeight]

@[simp] theorem compWeight_append (α β : List ℕ+) :
    compWeight (α ++ β) = compWeight α + compWeight β := by simp [compWeight]

@[simp] theorem compWeight_reverse (α : List ℕ+) : compWeight α.reverse = compWeight α := by
  simp [compWeight]

/-- A strong composition has weight $0$ if and only if it is empty. -/
@[simp] theorem compWeight_eq_zero_iff {α : List ℕ+} : compWeight α = 0 ↔ α = [] := by
  cases α with
  | nil => simp
  | cons a α =>
    simp only [compWeight_cons, Nat.add_eq_zero_iff, PNat.ne_zero, false_and, reduceCtorEq]

/-- The number of parts of a strong composition does not exceed its weight. -/
theorem length_le_compWeight (α : List ℕ+) : α.length ≤ compWeight α := by
  induction α with
  | nil => simp
  | cons a α ih =>
    have ha : 1 ≤ (a : ℕ) := a.pos
    simp only [List.length_cons, compWeight_cons]; omega

/-- The finite set of all strong compositions of weight $n$, constructed recursively by choosing
the weight of the tail strictly below $n$ and prepending the remaining positive part. -/
def compsOfWeight : ℕ → Finset (List ℕ+)
  | 0 => {[]}
  | n + 1 =>
    Finset.univ.biUnion fun i : Fin (n + 1) ↦
      (compsOfWeight i.val).image (fun α ↦ Nat.toPNat (n +
        1 - i.val) (Nat.sub_pos_of_lt i.isLt) :: α)

/-- The only strong composition of weight $0$ is the empty composition. -/
@[simp] theorem compsOfWeight_zero : compsOfWeight 0 = {[]} := by rw [compsOfWeight]

/-- Recursive decomposition of `NSym.compsOfWeight (n + 1)` by tail weight. -/
theorem compsOfWeight_succ (n : ℕ) :
    compsOfWeight (n + 1) =
      Finset.univ.biUnion fun i : Fin (n + 1) ↦
        (compsOfWeight i.val).image
          (fun α ↦ Nat.toPNat (n + 1 - i.val) (Nat.sub_pos_of_lt i.isLt) :: α) := by
  rw [compsOfWeight]

/-- A list of positive integers belongs to `NSym.compsOfWeight n` if and only if its weight is
$n$. -/
@[simp] theorem mem_compsOfWeight_iff {n : ℕ} {α : List ℕ+} :
    α ∈ compsOfWeight n ↔ compWeight α = n := by
  induction n using Nat.strong_induction_on generalizing α with
  | ind n ih =>
    cases n with
    | zero => simp [compsOfWeight_zero]
    | succ n =>
      rw [compsOfWeight_succ, Finset.mem_biUnion]
      constructor
      · rintro ⟨i, -, hα⟩
        rw [Finset.mem_image] at hα
        rcases hα with ⟨β, hβ, rfl⟩
        have hβw : compWeight β = i.val := (ih i.val i.isLt).mp hβ
        rw [compWeight_cons, Nat.toPNat, PNat.mk_coe, hβw]; omega
      · intro hw
        cases α with
        | nil => simp at hw
        | cons a β =>
          rw [compWeight_cons] at hw
          have hβlt : compWeight β < n + 1 := by have ha : 0 < (a : ℕ) := a.pos; omega
          refine ⟨⟨compWeight β, hβlt⟩, Finset.mem_univ _, ?_⟩
          rw [Finset.mem_image]
          refine ⟨β, (ih (compWeight β) hβlt).mpr rfl, ?_⟩
          congr 1; apply PNat.eq
          change n + 1 - compWeight β = (a : ℕ); omega

private theorem card_compsOfWeight_succ_eq_sum (n : ℕ) :
    (compsOfWeight (n + 1)).card = ∑ i : Fin (n + 1), (compsOfWeight i.val).card := by
  rw [compsOfWeight_succ, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦
      (List.cons.inj h).2
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro α hi hj
    rw [Finset.mem_image] at hi hj
    rcases hi with ⟨_, _, rfl⟩
    rcases hj with ⟨_, _, hEq⟩
    have hval : n + 1 - j.val = n + 1 - i.val := congrArg PNat.val (List.cons.inj hEq).1
    exact hij (Fin.ext (by omega))

/-- For every $n \in \mathbb{N}$, there are $2^n$ strong compositions of $n + 1$. -/
@[simp] theorem card_compsOfWeight_succ (n : ℕ) : (compsOfWeight (n + 1)).card = 2 ^ n := by
  induction n with
  | zero => rw [card_compsOfWeight_succ_eq_sum, Fin.sum_univ_one]; simp
  | succ n ih =>
    rw [card_compsOfWeight_succ_eq_sum, Fin.sum_univ_castSucc]
    simp_rw [Fin.val_castSucc]
    rw [← card_compsOfWeight_succ_eq_sum]
    simp only [Fin.val_last, ih, pow_succ, mul_two]

/-- For every $n \in \mathbb{N}$, there are $2^{n - 1}$ strong compositions of $n$ (with
$2^{0 - 1} = 2^0 = 1$ for $n = 0$). -/
theorem card_compsOfWeight (n : ℕ) : (compsOfWeight n).card = 2 ^ (n - 1) := by
  cases n <;> simp

/-- Extract the strictly positive entries of an integer list as a strong composition. -/
def flattenIntList : List ℤ → List ℕ+
  | [] => []
  | m :: ms =>
    if h : 0 < m then Nat.toPNat m.toNat (by omega) :: flattenIntList ms
    else flattenIntList ms

@[simp] theorem flattenIntList_nil : flattenIntList [] = [] := rfl

@[simp] theorem flattenIntList_cons_pos {m : ℤ} (hm : 0 < m) (ms : List ℤ) :
    flattenIntList (m :: ms) = Nat.toPNat m.toNat (by omega) :: flattenIntList ms := by
  simp [flattenIntList, hm]

@[simp] theorem flattenIntList_cons_nonpos {m : ℤ} (hm : m ≤ 0) (ms : List ℤ) :
    flattenIntList (m :: ms) = flattenIntList ms := by
  simp [flattenIntList, not_lt.mpr hm]

theorem flattenIntList_cons_zero (ms : List ℤ) :
    flattenIntList (0 :: ms) = flattenIntList ms :=
  flattenIntList_cons_nonpos le_rfl ms

theorem flattenIntList_cons_pnat (a : ℕ+) (ms : List ℤ) :
    flattenIntList ((a.val : ℤ) :: ms) = a :: flattenIntList ms := by
  have ha : (0 : ℤ) < (a.val : ℤ) := Int.natCast_pos.mpr a.pos
  rw [flattenIntList_cons_pos ha]
  have hmk : Nat.toPNat (a.val : ℤ).toNat (by omega) = a := PNat.eq (by simp [Nat.toPNat])
  rw [hmk]

@[simp] theorem flattenIntList_append (l₁ l₂ : List ℤ) :
    flattenIntList (l₁ ++ l₂) = flattenIntList l₁ ++ flattenIntList l₂ := by
  induction l₁ with
  | nil => rfl
  | cons m ms ih =>
    by_cases hm : 0 < m
    · rw [List.cons_append, flattenIntList_cons_pos hm, flattenIntList_cons_pos hm, ih,
        List.cons_append]
    · rw [List.cons_append, flattenIntList_cons_nonpos (not_lt.mp hm),
        flattenIntList_cons_nonpos (not_lt.mp hm), ih]

@[simp] theorem flattenIntList_map_pnat (α : List ℕ+) :
    flattenIntList (α.map fun a ↦ (a.val : ℤ)) = α := by
  induction α with
  | nil => rfl
  | cons a α ih => rw [List.map_cons, flattenIntList_cons_pnat, ih]

/-- If every entry of an integer list `l` is nonnegative, then the weight of `flattenIntList l`
equals the sum of `l`. -/
theorem compWeight_flattenIntList {l : List ℤ} (hl : ∀ x ∈ l, 0 ≤ x) :
    (compWeight (flattenIntList l) : ℤ) = l.sum := by
  induction l with
  | nil => simp
  | cons m ms ih =>
    have hm : 0 ≤ m := hl m List.mem_cons_self
    have hms : ∀ x ∈ ms, 0 ≤ x := fun x hx ↦ hl x (List.mem_cons_of_mem m hx)
    rcases lt_or_eq_of_le hm with hpos | rfl
    · rw [flattenIntList_cons_pos hpos, compWeight_cons, Nat.cast_add, Nat.toPNat, PNat.mk_coe,
        Int.toNat_of_nonneg hm, ih hms, List.sum_cons]
    · rw [flattenIntList_cons_zero, ih hms, List.sum_cons, zero_add]

/-- Extract the strictly positive entries of a finite integer tuple `v : Fin k → ℤ` in order as a
strong composition. -/
def flattenIntSeq {k : ℕ} (v : Fin k → ℤ) : List ℕ+ := flattenIntList (List.ofFn v)

/-- Definitional expansion of `NSym.flattenIntSeq`. -/
theorem flattenIntSeq_def {k : ℕ} (v : Fin k → ℤ) :
    flattenIntSeq v = flattenIntList (List.ofFn v) := rfl

@[simp] theorem flattenIntSeq_zero (v : Fin 0 → ℤ) : flattenIntSeq v = [] := rfl

@[simp] theorem flattenIntSeq_cons_pos {k : ℕ} {m : ℤ} (hm : 0 < m) (v : Fin k → ℤ) :
    flattenIntSeq (Fin.cons m v) = Nat.toPNat m.toNat (by omega) :: flattenIntSeq v := by
  rw [flattenIntSeq_def, List.ofFn_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  exact flattenIntList_cons_pos hm (List.ofFn v)

@[simp] theorem flattenIntSeq_cons_nonpos {k : ℕ} {m : ℤ} (hm : m ≤ 0) (v : Fin k → ℤ) :
    flattenIntSeq (Fin.cons m v) = flattenIntSeq v := by
  rw [flattenIntSeq_def, List.ofFn_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  exact flattenIntList_cons_nonpos hm (List.ofFn v)

/-- If every entry of `v : Fin k → ℤ` is nonnegative, then the weight of `flattenIntSeq v` equals
the sum `∑ i, v i`. -/
theorem compWeight_flattenIntSeq {k : ℕ} {v : Fin k → ℤ} (hv : ∀ i, 0 ≤ v i) :
    (compWeight (flattenIntSeq v) : ℤ) = ∑ i, v i := by
  rw [flattenIntSeq_def, compWeight_flattenIntList, List.sum_ofFn]
  intro x hx
  rw [List.mem_ofFn] at hx
  rcases hx with ⟨i, rfl⟩
  exact hv i

end Compositions

/-! ### Complete Homogeneous Basis, Coordinate Functionals, and Generators -/

section SemiringStructure

variable {R : Type*} [Semiring R]

/-- The complete homogeneous basis element $H_\alpha = H_{\alpha_1} \cdots H_{\alpha_r}$ in
`NSym R`, indexed by a strong composition $\alpha \in \mathrm{List}\,\mathbb{N}_+$. -/
noncomputable def HBasis (α : List ℕ+) : NSym R :=
  MonoidAlgebra.single (FreeMonoid.ofList α) (1 : R)

/-- Definitional expansion of `NSym.HBasis`. -/
theorem HBasis_def (α : List ℕ+) :
    (HBasis α : NSym R) = MonoidAlgebra.single (FreeMonoid.ofList α) (1 : R) := rfl

@[simp] theorem HBasis_nil : (HBasis ([] : List ℕ+) : NSym R) = 1 := rfl

@[simp] theorem HBasis_mul (α β : List ℕ+) :
    (HBasis α : NSym R) * HBasis β = HBasis (α ++ β) := by simp [HBasis_def]

/-- Decomposing $H_{a :: \alpha}$ into $H_{[a]} H_\alpha$. -/
theorem HBasis_cons (a : ℕ+) (α : List ℕ+) :
    (HBasis (a :: α) : NSym R) = HBasis [a] * HBasis α := by
  rw [HBasis_mul, List.singleton_append]

/-- The product of a list of complete homogeneous basis elements is indexed by their
concatenation. -/
@[simp] theorem HBasis_prod (L : List (List ℕ+)) :
    (L.map (HBasis (R := R))).prod = HBasis L.flatten := by
  induction L with
  | nil => simp
  | cons α L ih => simp [ih]

/-- Over a nontrivial semiring, the basis indexing $\alpha \mapsto H_\alpha$ is injective. -/
theorem HBasis_injective [Nontrivial R] : Function.Injective (HBasis (R := R)) := fun _ _ h ↦
  congrArg FreeMonoid.toList ((MonoidAlgebra.single_left_inj (one_ne_zero (α := R))).mp h)

@[simp] theorem HBasis_inj [Nontrivial R] {α β : List ℕ+} :
    (HBasis α : NSym R) = HBasis β ↔ α = β :=
  HBasis_injective.eq_iff

@[simp] theorem HBasis_ne_zero [Nontrivial R] (α : List ℕ+) : (HBasis α : NSym R) ≠ 0 := by
  rw [HBasis_def]; exact MonoidAlgebra.single_ne_zero.mpr one_ne_zero

/-- The $R$-linear functional extracting the coefficient of $H_\alpha$ in an element of `NSym R`. -/
noncomputable def coeffH (α : List ℕ+) : NSym R →ₗ[R] R where
  toFun f := f.coeff (FreeMonoid.ofList α)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `NSym.coeffH`. -/
theorem coeffH_def (α : List ℕ+) (f : NSym R) : coeffH α f = f.coeff (FreeMonoid.ofList α) := rfl

@[simp] theorem coeffH_HBasis (α β : List ℕ+) :
    coeffH α (HBasis β : NSym R) = if β = α then 1 else 0 := by
  classical
  rw [coeffH_def, HBasis_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr
    ⟨fun h ↦ (congrArg FreeMonoid.toList h).symm, fun h ↦ congrArg FreeMonoid.ofList h.symm⟩
    rfl rfl

@[simp] theorem coeffH_one (α : List ℕ+) :
    coeffH α (1 : NSym R) = if [] = α then 1 else 0 := by
  rw [← HBasis_nil, coeffH_HBasis]

/-- Two elements of `NSym R` are equal if and only if all their `coeffH` coordinates coincide. -/
theorem ext_coeffH {f g : NSym R} (h : ∀ α : List ℕ+, coeffH α f = coeffH α g) : f = g := by
  ext w; simpa only [coeffH_def, FreeMonoid.ofList_toList] using h w.toList

variable (R) in
/-- The free $R$-module basis $\{H_\alpha\}_{\alpha \in \mathrm{List}\,\mathbb{N}_+}$ of
`NSym R`. -/
noncomputable def basisH : Module.Basis (List ℕ+) R (NSym R) :=
  (MonoidAlgebra.basis (FreeMonoid ℕ+) R).reindex FreeMonoid.toListEquiv

@[simp] theorem basisH_apply (α : List ℕ+) : basisH R α = HBasis α := by
  rw [basisH, Module.Basis.reindex_apply, MonoidAlgebra.basis_apply]; rfl

@[simp] theorem basisH_repr_apply (f : NSym R) (α : List ℕ+) :
    (basisH R).repr f α = coeffH α f := by
  rw [basisH, Module.Basis.repr_reindex_apply]; rfl

/-- Every element of `NSym R` expands uniquely as a finite $R$-linear combination of `HBasis`
elements with coefficients given by `coeffH`. -/
theorem eq_sum_coeffH_smul_HBasis (f : NSym R) :
    f = ∑ α ∈ ((basisH R).repr f).support, coeffH α f • HBasis α := by
  conv_lhs => rw [← (basisH R).linearCombination_repr f]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [basisH_repr_apply, basisH_apply]

/-- The complete homogeneous basis elements $H_\alpha$ are $R$-linearly independent in `NSym R`. -/
theorem linearIndependent_HBasis : LinearIndependent R (HBasis (R := R)) := by
  have hfun : (HBasis (R := R)) = ⇑(basisH R) := funext fun α ↦ (basisH_apply α).symm
  rw [hfun]; exact (basisH R).linearIndependent

/-- The complete homogeneous basis elements $H_\alpha$ span `NSym R` as an $R$-module. -/
theorem span_HBasis : Submodule.span R (Set.range (HBasis (R := R))) = ⊤ := by
  have hfun : (HBasis (R := R)) = ⇑(basisH R) := funext fun α ↦ (basisH_apply α).symm
  rw [hfun]; exact (basisH R).span_eq

/-- The integer-indexed complete homogeneous generator $H_m \in \mathrm{NSym}(R)$:
$H_m = 0$ for $m < 0$, $H_0 = 1$, and $H_m = H_{[m]}$ for $m > 0$. -/
noncomputable def HGen (m : ℤ) : NSym R :=
  if h : 0 < m then HBasis [Nat.toPNat m.toNat (by omega)]
  else if m = 0 then 1
  else 0

/-- Definitional expansion of `NSym.HGen`. -/
theorem HGen_def (m : ℤ) :
    (HGen m : NSym R) =
      if h : 0 < m then HBasis [Nat.toPNat m.toNat (by omega)]
      else if m = 0 then 1
      else 0 := rfl

@[simp] theorem HGen_of_neg {m : ℤ} (hm : m < 0) : (HGen m : NSym R) = 0 := by
  rw [HGen_def, dite_eq_right (not_lt.mpr hm.le), ite_eq_right hm.ne]

@[simp] theorem HGen_zero : (HGen 0 : NSym R) = 1 := by
  rw [HGen_def, dite_eq_right (lt_irrefl 0), ite_eq_left rfl]

@[simp] theorem HGen_of_pos {m : ℤ} (hm : 0 < m) :
    (HGen m : NSym R) = HBasis [Nat.toPNat m.toNat (by omega)] := by
  rw [HGen_def, dite_eq_left hm]

/-- On a positive natural number coerced to `ℤ`, `HGen a` is the singleton basis element
`HBasis [a]`. -/
theorem HGen_pnat (a : ℕ+) : (HGen (a.val : ℤ) : NSym R) = HBasis [a] := by
  have ha : (0 : ℤ) < (a.val : ℤ) := Int.natCast_pos.mpr a.pos
  rw [HGen_of_pos ha]
  have hmk : Nat.toPNat (a.val : ℤ).toNat (by omega) = a := PNat.eq (by simp [Nat.toPNat])
  rw [hmk]

/-- Coordinate formula for the integer-indexed generator $H_m$. -/
theorem coeffH_HGen (α : List ℕ+) (m : ℤ) :
    coeffH α (HGen m : NSym R) = if 0 ≤ m ∧ flattenIntList [m] = α then 1 else 0 := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · simp [hm, not_le.mpr hm]
  · simp
  · simp [hm, hm.le]

/-- Ordered product $H_{l_1} \cdots H_{l_k} \in \mathrm{NSym}(R)$ for an integer list `l`. -/
noncomputable def HList (l : List ℤ) : NSym R := (l.map (HGen (R := R))).prod

/-- Definitional expansion of `NSym.HList`. -/
theorem HList_def (l : List ℤ) : (HList l : NSym R) = (l.map (HGen (R := R))).prod := rfl

@[simp] theorem HList_nil : (HList ([] : List ℤ) : NSym R) = 1 := rfl

@[simp] theorem HList_cons (m : ℤ) (l : List ℤ) :
    (HList (m :: l) : NSym R) = HGen m * HList l := rfl

theorem HList_singleton (m : ℤ) : (HList [m] : NSym R) = HGen m := by simp [HList_def]

@[simp] theorem HList_append (l₁ l₂ : List ℤ) :
    (HList (l₁ ++ l₂) : NSym R) = HList l₁ * HList l₂ := by simp [HList_def]

@[simp] theorem HList_map_pnat (α : List ℕ+) :
    (HList (α.map fun a ↦ (a.val : ℤ)) : NSym R) = HBasis α := by
  induction α with
  | nil => simp
  | cons a α ih => rw [List.map_cons, HList_cons, HGen_pnat, ih, ← HBasis_cons]

/-- If an integer list contains a negative entry, its ordered complete homogeneous product
vanishes. -/
theorem HList_eq_zero_of_exists_neg {l : List ℤ} (h : ∃ m ∈ l, m < 0) :
    (HList l : NSym R) = 0 := by
  rcases h with ⟨m, hm, hneg⟩
  exact List.prod_eq_zero (List.mem_map.mpr ⟨m, hm, HGen_of_neg hneg⟩)

/-- If every entry of an integer list `l` is nonnegative, `HList l` equals the basis element
indexed by `flattenIntList l`. -/
theorem HList_eq_HBasis_flattenIntList {l : List ℤ} (hl : ∀ m ∈ l, 0 ≤ m) :
    (HList l : NSym R) = HBasis (flattenIntList l) := by
  induction l with
  | nil => simp
  | cons m ms ih =>
    have hm : 0 ≤ m := hl m List.mem_cons_self
    have hms : ∀ x ∈ ms, 0 ≤ x := fun x hx ↦ hl x (List.mem_cons_of_mem m hx)
    rcases lt_or_eq_of_le hm with hpos | rfl
    · rw [HList_cons, HGen_of_pos hpos, ih hms, flattenIntList_cons_pos hpos, ← HBasis_cons]
    · rw [HList_cons, HGen_zero, one_mul, ih hms, flattenIntList_cons_zero]

/-- Coordinate formula for `HList l`: the coefficient of $H_\alpha$ is $1$ if all entries of `l`
are nonnegative and flatten to $\alpha$, and $0$ otherwise. -/
theorem coeffH_HList (α : List ℕ+) (l : List ℤ) :
    coeffH α (HList l : NSym R) =
      if (∀ m ∈ l, 0 ≤ m) ∧ flattenIntList l = α then 1 else 0 := by
  by_cases hl : ∀ m ∈ l, 0 ≤ m
  · rw [HList_eq_HBasis_flattenIntList hl, coeffH_HBasis]
    exact if_congr ⟨fun h ↦ ⟨hl, h⟩, And.right⟩ rfl rfl
  · have hneg : ∃ m ∈ l, m < 0 := by push Not at hl; exact hl
    rw [HList_eq_zero_of_exists_neg hneg, map_zero, ite_eq_right (by simp [hl])]

/-- Ordered product $H_{v_0} \cdots H_{v_{k-1}} \in \mathrm{NSym}(R)$ for a finite tuple
`v : Fin k → ℤ`. -/
noncomputable def HSeq {k : ℕ} (v : Fin k → ℤ) : NSym R := HList (List.ofFn v)

/-- Definitional expansion of `NSym.HSeq`. -/
theorem HSeq_def {k : ℕ} (v : Fin k → ℤ) : (HSeq v : NSym R) = HList (List.ofFn v) := rfl

@[simp] theorem HSeq_zero (v : Fin 0 → ℤ) : (HSeq v : NSym R) = 1 := rfl

@[simp] theorem HSeq_cons {k : ℕ} (m : ℤ) (v : Fin k → ℤ) :
    (HSeq (Fin.cons m v) : NSym R) = HGen m * HSeq v := by
  rw [HSeq_def, List.ofFn_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; rfl

/-- If a finite integer tuple `v` has a negative entry, then `HSeq v = 0`. -/
theorem HSeq_eq_zero_of_exists_neg {k : ℕ} {v : Fin k → ℤ} (h : ∃ i, v i < 0) :
    (HSeq v : NSym R) = 0 := by
  rcases h with ⟨i, hi⟩
  exact HList_eq_zero_of_exists_neg ⟨v i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩

/-- If every entry of `v : Fin k → ℤ` is nonnegative, `HSeq v` equals the basis element indexed by
`flattenIntSeq v`. -/
theorem HSeq_eq_HBasis_flattenIntSeq {k : ℕ} {v : Fin k → ℤ} (hv : ∀ i, 0 ≤ v i) :
    (HSeq v : NSym R) = HBasis (flattenIntSeq v) := by
  rw [HSeq_def, flattenIntSeq_def]
  refine HList_eq_HBasis_flattenIntList fun m hm ↦ ?_
  rw [List.mem_ofFn] at hm; rcases hm with ⟨i, rfl⟩; exact hv i

/-- Coordinate formula for `HSeq v`: the coefficient of $H_\alpha$ is $1$ if all entries of `v`
are nonnegative and flatten to $\alpha$, and $0$ otherwise. -/
theorem coeffH_HSeq {k : ℕ} (α : List ℕ+) (v : Fin k → ℤ) :
    coeffH α (HSeq v : NSym R) =
      if (∀ i, 0 ≤ v i) ∧ flattenIntSeq v = α then 1 else 0 := by
  rw [HSeq_def, coeffH_HList, flattenIntSeq_def]
  have hiff : (∀ m ∈ List.ofFn v, 0 ≤ m) ↔ ∀ i, 0 ≤ v i := by simp [List.mem_ofFn]
  simp only [hiff]

/-- Base change `NSym R →+* NSym S` induced by a semiring homomorphism `φ : R →+* S`, acting
coefficientwise in the complete homogeneous basis. -/
noncomputable def map {S : Type*} [Semiring S] (φ : R →+* S) : NSym R →+* NSym S :=
  MonoidAlgebra.mapRingHom (FreeMonoid ℕ+) φ

/-- Definitional expansion of `NSym.map`. -/
theorem map_def {S : Type*} [Semiring S] (φ : R →+* S) :
    map φ = MonoidAlgebra.mapRingHom (FreeMonoid ℕ+) φ := rfl

@[simp] theorem coeffH_map {S : Type*} [Semiring S] (φ : R →+* S) (f : NSym R) (α : List ℕ+) :
    coeffH α (map φ f) = φ (coeffH α f) :=
  MonoidAlgebra.coeff_mapRingHom φ f (FreeMonoid.ofList α)

@[simp] theorem map_HBasis {S : Type*} [Semiring S] (φ : R →+* S) (α : List ℕ+) :
    map φ (HBasis α) = HBasis α := by simp [map_def, HBasis_def]

@[simp] theorem map_HGen {S : Type*} [Semiring S] (φ : R →+* S) (m : ℤ) :
    map φ (HGen m) = HGen m := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · simp [hm]
  · simp
  · simp [hm]

@[simp] theorem map_HList {S : Type*} [Semiring S] (φ : R →+* S) (l : List ℤ) :
    map φ (HList l) = HList l := by
  rw [HList_def, HList_def, map_list_prod, List.map_map]; simp [Function.comp_def]

@[simp] theorem map_HSeq {S : Type*} [Semiring S] {k : ℕ} (φ : R →+* S) (v : Fin k → ℤ) :
    map φ (HSeq v) = HSeq v :=
  map_HList φ (List.ofFn v)

@[simp] theorem map_id : map (RingHom.id R) = RingHom.id (NSym R) :=
  MonoidAlgebra.mapRingHom_id

@[simp] theorem map_comp {S T : Type*} [Semiring S] [Semiring T] (ψ : S →+* T) (φ : R →+* S) :
    map (ψ.comp φ) = (map ψ).comp (map φ) :=
  MonoidAlgebra.mapRingHom_comp ψ φ

/-- Base change along an injective semiring homomorphism is injective on `NSym`. -/
theorem map_injective {S : Type*} [Semiring S] {φ : R →+* S} (hφ : Function.Injective φ) :
    Function.Injective (map φ) := fun _ _ hfg ↦
  ext_coeffH fun α ↦ hφ (by rw [← coeffH_map, ← coeffH_map, hfg])

end SemiringStructure

/-! ### Universal Property and Forgetful Homomorphism to Symmetric Polynomials -/

section AlgebraStructure

variable {R : Type*} [CommSemiring R]

/-- Universal property of `NSym R` as the free associative unital $R$-algebra on the generators
$\{H_n\}_{n \in \mathbb{N}_+}$: lifts any family $f : \mathbb{N}_+ \to A$ into an $R$-algebra
homomorphism $\mathrm{NSym}(R) \to_R A$. -/
noncomputable def lift {A : Type*} [Semiring A] [Algebra R A] (f : ℕ+ → A) :
    NSym R →ₐ[R] A :=
  MonoidAlgebra.lift R A (FreeMonoid ℕ+) (FreeMonoid.lift f)

/-- Definitional expansion of `NSym.lift`. -/
theorem lift_def {A : Type*} [Semiring A] [Algebra R A] (f : ℕ+ → A) :
    (lift (R := R) f : NSym R →ₐ[R] A) =
      MonoidAlgebra.lift R A (FreeMonoid ℕ+) (FreeMonoid.lift f) := rfl

@[simp] theorem lift_HBasis {A : Type*} [Semiring A] [Algebra R A] (f : ℕ+ → A) (α : List ℕ+) :
    lift (R := R) f (HBasis α) = (α.map f).prod := by
  rw [lift_def, HBasis_def, MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_ofList]

/-- Evaluating `NSym.lift f` on a positive generator $H_a$. -/
theorem lift_HGen_pnat {A : Type*} [Semiring A] [Algebra R A] (f : ℕ+ → A) (a : ℕ+) :
    lift (R := R) f (HGen (a.val : ℤ)) = f a := by
  rw [HGen_pnat, lift_HBasis, List.map_singleton, List.prod_singleton]

/-- Evaluating `NSym.lift f` on an arbitrary integer-indexed generator $H_m$. -/
theorem lift_HGen {A : Type*} [Semiring A] [Algebra R A] (f : ℕ+ → A) (m : ℤ) :
    lift (R := R) f (HGen m) =
      if h : 0 < m then f (Nat.toPNat m.toNat (by omega))
      else if m = 0 then 1
      else 0 := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · simp [hm, not_lt.mpr hm.le, hm.ne]
  · simp
  · simp [hm]

/-- Evaluating `NSym.lift f` on an ordered product `HList l`. -/
theorem lift_HList {A : Type*} [Semiring A] [Algebra R A] (f : ℕ+ → A) (l : List ℤ) :
    lift (R := R) f (HList l) =
      (l.map fun m ↦
        if h : 0 < m then f (Nat.toPNat m.toNat (by omega))
        else if m = 0 then 1
        else 0).prod := by
  rw [HList_def, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun m _ ↦ lift_HGen f m)

/-- Evaluating `NSym.lift f` on an ordered tuple product `HSeq v`. -/
theorem lift_HSeq {A : Type*} [Semiring A] [Algebra R A] {k : ℕ} (f : ℕ+ → A) (v : Fin k → ℤ) :
    lift (R := R) f (HSeq v) =
      ((List.ofFn v).map fun m ↦
        if h : 0 < m then f (Nat.toPNat m.toNat (by omega))
        else if m = 0 then 1
        else 0).prod :=
  lift_HList f (List.ofFn v)

/-- Two $R$-algebra homomorphisms out of `NSym R` are equal if they agree on every singleton
generator $H_{[a]}$ ($a \in \mathbb{N}_+$). -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A] {φ₁ φ₂ : NSym R →ₐ[R] A}
    (h : ∀ a : ℕ+, φ₁ (HBasis [a]) = φ₂ (HBasis [a])) : φ₁ = φ₂ := by
  apply MonoidAlgebra.algHom_ext
  · intro w
    induction w using FreeMonoid.inductionOn' with
    | one => change φ₁ (HBasis []) = φ₂ (HBasis []); simp
    | of_mul a w ih =>
      have hmul : (MonoidAlgebra.single (FreeMonoid.of a * w) (1 : R) : NSym R) =
          HBasis [a] * MonoidAlgebra.single w 1 := by
        rw [HBasis_def, MonoidAlgebra.single_mul_single, one_mul, FreeMonoid.ofList_singleton]
      rw [hmul, map_mul, map_mul, h a, ih]
  · ext

/-- Uniqueness of the universal lift: every $R$-algebra homomorphism out of `NSym R` is the lift
of its restriction to the generators $H_{[a]}$. -/
theorem lift_unique {A : Type*} [Semiring A] [Algebra R A] (φ : NSym R →ₐ[R] A) :
    lift (fun a : ℕ+ ↦ φ (HBasis [a])) = φ :=
  algHom_ext fun a ↦ by simp

/-- Post-composition of `NSym.lift f` with an $R$-algebra homomorphism `g`. -/
theorem comp_lift {A B : Type*} [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
    (g : A →ₐ[R] B) (f : ℕ+ → A) :
    g.comp (lift (R := R) f) = lift (g ∘ f) :=
  algHom_ext fun a ↦ by simp

/-- The forgetful $R$-algebra homomorphism
$\chi_\sigma : \mathrm{NSym}(R) \to R[x_i : i \in \sigma]$ sending each complete homogeneous
generator $H_n$ to the complete homogeneous symmetric polynomial $h_n(x_\sigma)$. -/
noncomputable def forgetToMvPoly (σ : Type*) [Fintype σ] [DecidableEq σ] :
    NSym R →ₐ[R] MvPolynomial σ R :=
  lift fun a : ℕ+ ↦ MvPolynomial.hsymm σ R a.val

/-- Definitional expansion of `NSym.forgetToMvPoly`. -/
theorem forgetToMvPoly_def (σ : Type*) [Fintype σ] [DecidableEq σ] :
    (forgetToMvPoly (R := R) σ : NSym R →ₐ[R] MvPolynomial σ R) =
      lift fun a : ℕ+ ↦ MvPolynomial.hsymm σ R a.val := rfl

@[simp] theorem forgetToMvPoly_HBasis (σ : Type*) [Fintype σ] [DecidableEq σ] (α : List ℕ+) :
    forgetToMvPoly σ (HBasis α : NSym R) =
      (α.map fun a : ℕ+ ↦ MvPolynomial.hsymm σ R a.val).prod :=
  lift_HBasis (fun a : ℕ+ ↦ MvPolynomial.hsymm σ R a.val) α

@[simp] theorem forgetToMvPoly_HGen (σ : Type*) [Fintype σ] [DecidableEq σ] (m : ℤ) :
    forgetToMvPoly σ (HGen m : NSym R) = TauCeti.hsymmInt σ R m := by
  rw [forgetToMvPoly_def, lift_HGen]
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [dite_eq_right (not_lt.mpr hm.le), ite_eq_right hm.ne, TauCeti.hsymmInt_of_neg hm]
  · rw [dite_eq_right (lt_irrefl 0), ite_eq_left rfl, TauCeti.hsymmInt_zero]
  · rw [dite_eq_left hm, TauCeti.hsymmInt_of_nonneg hm.le, Nat.toPNat, PNat.mk_coe]

@[simp] theorem forgetToMvPoly_HList (σ : Type*) [Fintype σ] [DecidableEq σ] (l : List ℤ) :
    forgetToMvPoly σ (HList l : NSym R) = (l.map (TauCeti.hsymmInt σ R)).prod := by
  rw [HList_def, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun m _ ↦ forgetToMvPoly_HGen σ m)

@[simp] theorem forgetToMvPoly_HSeq (σ : Type*) [Fintype σ] [DecidableEq σ] {k : ℕ}
    (v : Fin k → ℤ) :
    forgetToMvPoly σ (HSeq v : NSym R) = ∏ i : Fin k, TauCeti.hsymmInt σ R (v i) := by
  rw [HSeq_def, forgetToMvPoly_HList, List.map_ofFn, List.prod_ofFn]; rfl

/-- Every polynomial in the image of `NSym.forgetToMvPoly σ` is symmetric in the variables `σ`. -/
theorem forgetToMvPoly_isSymmetric (σ : Type*) [Fintype σ] [DecidableEq σ] (f : NSym R) :
    (forgetToMvPoly σ f).IsSymmetric := by
  intro e
  have hcomp : (MvPolynomial.rename e : MvPolynomial σ R →ₐ[R] MvPolynomial σ R).comp
      (forgetToMvPoly σ) = forgetToMvPoly σ :=
    algHom_ext fun a ↦ by simp [MvPolynomial.rename_hsymm]
  exact DFunLike.congr_fun hcomp f

/-- Naturality of the forgetful homomorphism under coefficient base change `φ : R →+* S`. -/
theorem map_forgetToMvPoly {S : Type*} [CommSemiring S] (σ : Type*) [Fintype σ] [DecidableEq σ]
    (φ : R →+* S) (f : NSym R) :
    MvPolynomial.map φ (forgetToMvPoly σ f) = forgetToMvPoly σ (map φ f) := by
  have hcomp : (MvPolynomial.map φ).comp (forgetToMvPoly (R := R) σ).toRingHom =
      (forgetToMvPoly (R := S) σ).toRingHom.comp (map φ) := by
    apply MonoidAlgebra.ringHom_ext
    · intro r
      change MvPolynomial.map φ (forgetToMvPoly σ (algebraMap R (NSym R) r)) =
        forgetToMvPoly σ (map φ (algebraMap R (NSym R) r))
      have hmap : map φ (algebraMap R (NSym R) r) = algebraMap S (NSym S) (φ r) := by
        simp [map_def, MonoidAlgebra.coe_algebraMap]
      rw [AlgHom.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.map_C, hmap,
        AlgHom.commutes, MvPolynomial.algebraMap_eq]
    · intro w
      change MvPolynomial.map φ (forgetToMvPoly σ (HBasis w.toList)) =
        forgetToMvPoly σ (map φ (HBasis w.toList))
      rw [map_HBasis, forgetToMvPoly_HBasis, forgetToMvPoly_HBasis, map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun a _ ↦ MvPolynomial.map_hsymm σ R a.val φ)
  exact DFunLike.congr_fun hcomp f

end AlgebraStructure

/-! ### Non-Degeneracy and Noncommutativity Witnesses -/

section Witnesses

/-- Over any nontrivial semiring $R$, the basis elements $H_{[1, 2]}$ and $H_{[2, 1]}$ are
distinct in `NSym R`. -/
theorem HBasis_one_two_ne_two_one {R : Type*} [Semiring R] [Nontrivial R] :
    (HBasis [(1 : ℕ+), 2] : NSym R) ≠ HBasis [(2 : ℕ+), 1] := fun h ↦
  absurd (congrArg PNat.val (List.cons.inj (HBasis_injective h)).1) (by decide)

/-- Over any nontrivial semiring $R$, the generators $H_1$ and $H_2$ do not commute in `NSym R`. -/
theorem not_commute_HGen_one_two {R : Type*} [Semiring R] [Nontrivial R] :
    ¬ Commute (HGen 1 : NSym R) (HGen 2) := by
  intro hcomm
  have h1 : (HGen 1 : NSym R) = HBasis [(1 : ℕ+)] := HGen_pnat 1
  have h2 : (HGen 2 : NSym R) = HBasis [(2 : ℕ+)] := HGen_pnat 2
  have hEq : (HBasis [(1 : ℕ+), 2] : NSym R) = HBasis [(2 : ℕ+), 1] := by
    calc
      (HBasis [(1 : ℕ+), 2] : NSym R) = HBasis [(1 : ℕ+)] * HBasis [(2 : ℕ+)] := by
        rw [HBasis_mul]; rfl
      _ = HGen 1 * HGen 2 := by rw [h1, h2]
      _ = HGen 2 * HGen 1 := hcomm.eq
      _ = HBasis [(2 : ℕ+)] * HBasis [(1 : ℕ+)] := by rw [h1, h2]
      _ = HBasis [(2 : ℕ+), 1] := by rw [HBasis_mul]; rfl
  exact HBasis_one_two_ne_two_one hEq

/-- The forgetful homomorphism collapses $H_{[1, 2]}$ and $H_{[2, 1]}$ in `MvPolynomial σ R`. -/
theorem forgetToMvPoly_HBasis_one_two_eq_two_one {R : Type*} [CommSemiring R]
    (σ : Type*) [Fintype σ] [DecidableEq σ] :
    forgetToMvPoly σ (HBasis [(1 : ℕ+), 2] : NSym R) =
      forgetToMvPoly σ (HBasis [(2 : ℕ+), 1]) := by
  simp [mul_comm]

/-- Over any nontrivial commutative semiring $R$, the forgetful homomorphism
`NSym.forgetToMvPoly σ` is not injective. -/
theorem not_injective_forgetToMvPoly {R : Type*} [CommSemiring R] [Nontrivial R]
    (σ : Type*) [Fintype σ] [DecidableEq σ] :
    ¬ Function.Injective (forgetToMvPoly (R := R) σ) :=
  fun hinj ↦ HBasis_one_two_ne_two_one (hinj (forgetToMvPoly_HBasis_one_two_eq_two_one σ))

end Witnesses

end NSym

module

public import PaperLib.InformationTheory.IndexCoding.Basic

/-!
# Generalized Index Coding, Clique-Cover Concatenation, Expanding Sequences, and Round Reduction

This module develops the generalized index coding model with $n$ symbols and $m$ receivers,
generalized clique-cover XOR codes and list concatenation, the Blasiak–Kleinberg–Lubetzky
expanding-sequence lower bound ($\mathrm{MES}(H) \le \beta(H)$), the literal-source erratum
witness on non-distinct requests, and the active-symbol digraph reduction for multi-round coding:

1. **Generalized instances and encodings** (`InformationTheory.GenIndexCoding`,
   `InformationTheory.GenIndexCoding.IsLoopless`, `InformationTheory.GenIndexCoding.HasFullDemand`,
   `InformationTheory.GenIndexCoding.IsIndexEncoding`): confusion characterization, identity codes,
   equivalence/injective transport, and tensor-product encodings.
2. **Generalized clique covers and concatenation**
   (`InformationTheory.GenIndexCoding.IsGenCliqueCoverOn`,
   `InformationTheory.GenIndexCoding.IsGenCliqueCover`,
   `InformationTheory.GenIndexCoding.genCliqueCoverEncoder`,
   `InformationTheory.GenIndexCoding.IsGenCliqueCoverIndexCode`): partial covers on receiver
   subsets, concatenation via `List.append` and `List.flatten`, singleton covers, and valid binary
   decoding of bit length `C.length`.
3. **Generalized finite-block cost and asymptotic rate**
   (`InformationTheory.GenIndexCoding.genBlockIndexCodingCost`,
   `InformationTheory.GenIndexCoding.genIndexCodingRate`): canonical binary reduction, linear upper
   bound `β_t(H) ≤ t * n`, global and positive-index subadditivity, Fekete convergence
   $\beta(H) = \lim_{t \to \infty} \beta_t(H) / t \le \beta_1(H) \le |C|$.
4. **Expanding sequences and BKL lower bound** (`InformationTheory.GenIndexCoding.IsExpandingSeq`,
   `InformationTheory.GenIndexCoding.mes`,
   `InformationTheory.GenIndexCoding.mes_le_genIndexCodingRate`,
   `InformationTheory.GenIndexCoding.IsNaiveExpandingSeq`): repaired Blasiak–Kleinberg–Lubetzky
   expanding-sequence definition (requiring both $r(s(b)) \neq r(s(a))$ and $r(s(b)) \notin N(s(a))$
   for $a < b$), standard Lean axioms forward-induction proof of $\mathrm{MES}(H) \le \beta(H)$
   under
   looplessness, and the explicit $(n, m) = (1, 2)$ erratum separation witness against the naive
   literal phrasing.
5. **Standard-to-generalized bridge and active-symbol round reduction**
   (`InformationTheory.GenIndexCoding.ofDigraph`,
   `InformationTheory.GenIndexCoding.activeDigraph`): lossless embedding of standard digraph
   instances, looplessness inheritance, reverse-topological extraction of expanding sequences from
   acyclic induced subdigraphs of `activeDigraph`, and projection of strict clique covers onto
   partial generalized clique covers.

## Main declarations

- `InformationTheory.GenIndexCoding`, `InformationTheory.GenIndexCoding.IsLoopless`,
  `InformationTheory.GenIndexCoding.HasFullDemand`,
  `InformationTheory.GenIndexCoding.IsIndexEncoding`,
  `InformationTheory.GenIndexCoding.isIndexEncoding_iff_forall_eq_of_eq_sideInfo`,
  `InformationTheory.GenIndexCoding.IsIndexEncoding.prod`
- `InformationTheory.GenIndexCoding.IsGenCliqueCoverOn`,
  `InformationTheory.GenIndexCoding.IsGenCliqueCoverOn.append`,
  `InformationTheory.GenIndexCoding.IsGenCliqueCover`,
  `InformationTheory.GenIndexCoding.genCliqueCoverEncoder`,
  `InformationTheory.GenIndexCoding.IsGenCliqueCoverIndexCode`,
  `InformationTheory.GenIndexCoding.IsGenCliqueCoverIndexCode.isIndexEncoding`,
  `InformationTheory.GenIndexCoding.IsGenCliqueCoverIndexCode.bitLength_eq`
- `InformationTheory.GenIndexCoding.genBlockIndexCodingCost`,
  `InformationTheory.GenIndexCoding.genIndexCodingRate`,
  `InformationTheory.GenIndexCoding.tendsto_genBlockIndexCodingCost_div_genIndexCodingRate`,
  `InformationTheory.GenIndexCoding.IsGenCliqueCover.genIndexCodingRate_le`
- `InformationTheory.GenIndexCoding.IsExpandingSeq`, `InformationTheory.GenIndexCoding.mes`,
  `InformationTheory.GenIndexCoding.IsExpandingSeq.card_le_genIndexCodingRate`,
  `InformationTheory.GenIndexCoding.mes_le_genIndexCodingRate`,
  `InformationTheory.GenIndexCoding.IsNaiveExpandingSeq`,
  `InformationTheory.GenIndexCoding.exists_genIndexCoding_isNaiveExpandingSeq_gt_rate`,
  `InformationTheory.GenIndexCoding.exists_not_isLoopless_mes_gt_genIndexCodingRate`
- `InformationTheory.GenIndexCoding.ofDigraph`,
  `InformationTheory.GenIndexCoding.genIndexCodingRate_ofDigraph`,
  `InformationTheory.GenIndexCoding.activeDigraph`,
  `InformationTheory.GenIndexCoding.isLoopless_activeDigraph`,
  `InformationTheory.GenIndexCoding.activeDigraph_isAcyclic_induce_isExpandingSeq`,
  `InformationTheory.GenIndexCoding.isCliqueCoverable_activeDigraph_exists_isGenCliqueCoverOn`

## References

* Dror Chawin, Ishay Haviv, *Improved Approximation Algorithms for Index Coding*,
  arXiv:2408.08382 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Function
open scoped Topology

namespace InformationTheory

/-- A generalized index coding instance with `n` message symbols and `m` receivers, specifying
for each receiver `j : Fin m` its requested symbol `req j : Fin n` and its side-information set
`side j : Finset (Fin n)`. -/
@[ext]
structure GenIndexCoding (n m : ℕ) where
  /-- The message symbol index requested by receiver `j`. -/
  req : Fin m → Fin n
  /-- The side-information symbol indices available to receiver `j`. -/
  side : Fin m → Finset (Fin n)

namespace GenIndexCoding

/-! ### 1. Instances, predicates, and generalized index encodings -/

section Encodings

variable {n m : ℕ}

/-- A generalized index coding instance is **loopless** if no receiver already possesses its own
requested symbol as side information. -/
def IsLoopless (H : GenIndexCoding n m) : Prop :=
  ∀ j : Fin m, H.req j ∉ H.side j

/-- Definitional unfolding of `GenIndexCoding.IsLoopless`. -/
lemma isLoopless_def (H : GenIndexCoding n m) :
    H.IsLoopless = ∀ j : Fin m, H.req j ∉ H.side j := rfl

/-- Logical characterization of `GenIndexCoding.IsLoopless`. -/
@[simp, grind =] theorem isLoopless_iff {H : GenIndexCoding n m} :
    H.IsLoopless ↔ ∀ j : Fin m, H.req j ∉ H.side j := .rfl

/-- A generalized index coding instance has **full demand** if every message symbol is requested
by at least one receiver. -/
def HasFullDemand (H : GenIndexCoding n m) : Prop :=
  Surjective H.req

/-- Definitional unfolding of `GenIndexCoding.HasFullDemand`. -/
lemma hasFullDemand_def (H : GenIndexCoding n m) :
    H.HasFullDemand = Surjective H.req := rfl

/-- Logical characterization of `GenIndexCoding.HasFullDemand`. -/
@[simp, grind =] theorem hasFullDemand_iff {H : GenIndexCoding n m} :
    H.HasFullDemand ↔ Surjective H.req := .rfl

/-- An encoding `enc : (Fin n → α) → β` is a valid **generalized index encoding** for `H` if
every receiver `j : Fin m` admits a decoder recovering `x (H.req j)` from `enc x` and
`x|_{H.side j}`. -/
def IsIndexEncoding (H : GenIndexCoding n m) {α β : Type*} (enc : (Fin n → α) → β) : Prop :=
  ∀ j : Fin m, ∃ dec : β × (H.side j → α) → α,
    ∀ x : Fin n → α, dec (enc x, Set.domRestrict (H.side j : Set (Fin n)) x) = x (H.req j)

/-- Definitional unfolding of `GenIndexCoding.IsIndexEncoding`. -/
lemma isIndexEncoding_def (H : GenIndexCoding n m) {α β : Type*} (enc : (Fin n → α) → β) :
    H.IsIndexEncoding enc =
      ∀ j : Fin m, ∃ dec : β × (H.side j → α) → α,
        ∀ x : Fin n → α,
          dec (enc x, Set.domRestrict (H.side j : Set (Fin n)) x) = x (H.req j) := rfl

/-- Logical characterization of `GenIndexCoding.IsIndexEncoding`. -/
@[grind =] theorem isIndexEncoding_iff {H : GenIndexCoding n m} {α β : Type*}
    {enc : (Fin n → α) → β} :
    H.IsIndexEncoding enc ↔
      ∀ j : Fin m, ∃ dec : β × (H.side j → α) → α,
        ∀ x : Fin n → α,
          dec (enc x, Set.domRestrict (H.side j : Set (Fin n)) x) = x (H.req j) := .rfl

/-- Agreement of a generalized index encoding and receiver `j`'s side information forces
agreement on `x (H.req j)`. -/
theorem IsIndexEncoding.eq_of_eq_sideInfo {H : GenIndexCoding n m} {α β : Type*}
    {enc : (Fin n → α) → β} (h : H.IsIndexEncoding enc) {j : Fin m} {x y : Fin n → α}
    (henc : enc x = enc y) (hside : ∀ i ∈ H.side j, x i = y i) :
    x (H.req j) = y (H.req j) := by
  obtain ⟨dec, hdec⟩ := h j
  have hres : Set.domRestrict (H.side j : Set (Fin n)) x =
      Set.domRestrict (H.side j : Set (Fin n)) y := by
    ext ⟨i, hi⟩
    exact hside i hi
  rw [← hdec x, ← hdec y, henc, hres]

/-- **Confusion characterization** for generalized index encodings on nonempty alphabets. -/
theorem isIndexEncoding_iff_forall_eq_of_eq_sideInfo {H : GenIndexCoding n m} {α β : Type*}
    [Nonempty α] {enc : (Fin n → α) → β} :
    H.IsIndexEncoding enc ↔
      ∀ (j : Fin m) (x y : Fin n → α),
        enc x = enc y → (∀ i ∈ H.side j, x i = y i) → x (H.req j) = y (H.req j) := by
  classical
  refine ⟨fun h _ _ _ henc hside ↦ h.eq_of_eq_sideInfo henc hside, fun h j ↦ ?_⟩
  let a₀ : α := Classical.arbitrary α
  refine ⟨fun p ↦
    if hex : ∃ x : Fin n → α,
        enc x = p.1 ∧ Set.domRestrict (H.side j : Set (Fin n)) x = p.2
    then (Classical.choose hex) (H.req j)
    else a₀, fun x ↦ ?_⟩
  have hex : ∃ y : Fin n → α,
      enc y = enc x ∧
        Set.domRestrict (H.side j : Set (Fin n)) y =
          Set.domRestrict (H.side j : Set (Fin n)) x :=
    ⟨x, rfl, rfl⟩
  dsimp only
  rw [dite_eq_left hex]
  obtain ⟨hyenc, hyres⟩ := Classical.choose_spec hex
  exact h j (Classical.choose hex) x hyenc fun i hi ↦ congrFun hyres ⟨i, hi⟩

/-- The trivial identity map on `Fin n → α` is always a valid generalized index encoding. -/
theorem isIndexEncoding_id (H : GenIndexCoding n m) (α : Type*) :
    H.IsIndexEncoding (id : (Fin n → α) → (Fin n → α)) :=
  fun j ↦ ⟨fun p ↦ p.1 (H.req j), fun _ ↦ rfl⟩

/-- Transport of `GenIndexCoding.IsIndexEncoding` along alphabet and broadcast equivalences. -/
theorem isIndexEncoding_comp_equiv {H : GenIndexCoding n m} {α₁ α₂ β₁ β₂ : Type*}
    (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) {enc : (Fin n → α₁) → β₁} :
    H.IsIndexEncoding (fun y : Fin n → α₂ ↦ e₂ (enc (e₁.symm ∘ y))) ↔
      H.IsIndexEncoding enc := by
  constructor
  · intro h j
    obtain ⟨dec, hdec⟩ := h j
    refine ⟨fun p ↦ e₁.symm (dec (e₂ p.1, fun u ↦ e₁ (p.2 u))), fun x ↦ ?_⟩
    have hcomp : e₁.symm ∘ (e₁ ∘ x) = x := by
      ext v
      simp
    have hx := hdec (e₁ ∘ x)
    dsimp only at hx
    have hres : Set.domRestrict (H.side j : Set (Fin n)) (e₁ ∘ x) =
        (fun u : H.side j ↦ e₁ (Set.domRestrict (H.side j : Set (Fin n)) x u)) := rfl
    rw [hcomp, hres] at hx
    dsimp only
    rw [hx]
    simp
  · intro h j
    obtain ⟨dec, hdec⟩ := h j
    refine ⟨fun p ↦ e₁ (dec (e₂.symm p.1, fun u ↦ e₁.symm (p.2 u))), fun y ↦ ?_⟩
    have hx := hdec (e₁.symm ∘ y)
    dsimp only
    simp only [Equiv.symm_apply_apply]
    have hres : Set.domRestrict (H.side j : Set (Fin n)) (e₁.symm ∘ y) =
        (fun u : H.side j ↦ e₁.symm (Set.domRestrict (H.side j : Set (Fin n)) y u)) := rfl
    rw [← hres, hx]
    simp

/-- Post-composing a generalized index encoding on a nonempty alphabet by an injective map yields
a generalized index encoding. -/
theorem isIndexEncoding_comp_injective {H : GenIndexCoding n m} {α β₁ β₂ : Type*} [Nonempty α]
    {f : β₁ → β₂} (hf : Injective f) {enc : (Fin n → α) → β₁} (h : H.IsIndexEncoding enc) :
    H.IsIndexEncoding (f ∘ enc) := by
  rw [isIndexEncoding_iff_forall_eq_of_eq_sideInfo] at h ⊢
  intro j x y henc hside
  exact h j x y (hf henc) hside

/-- Tensor-product (parallel) generalized index encoding on product alphabets `α₁ × α₂`. -/
theorem IsIndexEncoding.prod {H : GenIndexCoding n m} {α₁ α₂ β₁ β₂ : Type*}
    {enc₁ : (Fin n → α₁) → β₁} {enc₂ : (Fin n → α₂) → β₂}
    (h₁ : H.IsIndexEncoding enc₁) (h₂ : H.IsIndexEncoding enc₂) :
    H.IsIndexEncoding
      (fun x : Fin n → α₁ × α₂ ↦ (enc₁ (Prod.fst ∘ x), enc₂ (Prod.snd ∘ x))) := by
  intro j
  obtain ⟨dec₁, hdec₁⟩ := h₁ j
  obtain ⟨dec₂, hdec₂⟩ := h₂ j
  refine ⟨fun p ↦ (dec₁ (p.1.1, Prod.fst ∘ p.2), dec₂ (p.1.2, Prod.snd ∘ p.2)), fun x ↦ ?_⟩
  ext
  · exact hdec₁ (Prod.fst ∘ x)
  · exact hdec₂ (Prod.snd ∘ x)

end Encodings

/-! ### 2. Generalized clique covers and XOR codes -/

section CliqueCovers

variable {n m : ℕ}

/-- A list `C` of subsets of `Fin n` is a **partial generalized clique cover** for `H` on a
receiver subset `J : Set (Fin m)` if every receiver `j ∈ J` is covered by some `S ∈ C` satisfying
`H.req j ∈ S` and `S.erase (H.req j) ⊆ H.side j`. -/
def IsGenCliqueCoverOn (H : GenIndexCoding n m) (J : Set (Fin m))
    (C : List (Finset (Fin n))) : Prop :=
  ∀ j ∈ J, ∃ S ∈ C, H.req j ∈ S ∧ S.erase (H.req j) ⊆ H.side j

/-- Definitional unfolding of `GenIndexCoding.IsGenCliqueCoverOn`. -/
lemma isGenCliqueCoverOn_def (H : GenIndexCoding n m) (J : Set (Fin m))
    (C : List (Finset (Fin n))) :
    H.IsGenCliqueCoverOn J C =
      ∀ j ∈ J, ∃ S ∈ C, H.req j ∈ S ∧ S.erase (H.req j) ⊆ H.side j := rfl

/-- Logical characterization of `GenIndexCoding.IsGenCliqueCoverOn`. -/
@[grind =] theorem isGenCliqueCoverOn_iff {H : GenIndexCoding n m} {J : Set (Fin m)}
    {C : List (Finset (Fin n))} :
    H.IsGenCliqueCoverOn J C ↔
      ∀ j ∈ J, ∃ S ∈ C, H.req j ∈ S ∧ S.erase (H.req j) ⊆ H.side j := .rfl

/-- Partial generalized clique covers restrict downward to smaller receiver subsets. -/
theorem IsGenCliqueCoverOn.mono {H : GenIndexCoding n m} {J₁ J₂ : Set (Fin m)}
    {C : List (Finset (Fin n))} (hJ : J₁ ⊆ J₂) (hC : H.IsGenCliqueCoverOn J₂ C) :
    H.IsGenCliqueCoverOn J₁ C :=
  fun j hj ↦ hC j (hJ hj)

/-- Concatenating (`List.append`) two partial generalized clique covers yields a partial cover for
the union of their covered receiver subsets. -/
theorem IsGenCliqueCoverOn.append {H : GenIndexCoding n m} {J₁ J₂ : Set (Fin m)}
    {C₁ C₂ : List (Finset (Fin n))}
    (h₁ : H.IsGenCliqueCoverOn J₁ C₁) (h₂ : H.IsGenCliqueCoverOn J₂ C₂) :
    H.IsGenCliqueCoverOn (J₁ ∪ J₂) (C₁ ++ C₂) := by
  intro j hj
  rcases hj with hj₁ | hj₂
  · obtain ⟨S, hS, hreq, hsub⟩ := h₁ j hj₁
    exact ⟨S, List.mem_append_left C₂ hS, hreq, hsub⟩
  · obtain ⟨S, hS, hreq, hsub⟩ := h₂ j hj₂
    exact ⟨S, List.mem_append_right C₁ hS, hreq, hsub⟩

/-- Flattening a finite family of partial generalized clique covers yields a partial cover on the
union of their receiver sets. -/
theorem isGenCliqueCoverOn_ofFn_flatten {H : GenIndexCoding n m} {t : ℕ}
    {J : Fin t → Set (Fin m)} {C : Fin t → List (Finset (Fin n))}
    (hC : ∀ r : Fin t, H.IsGenCliqueCoverOn (J r) (C r)) :
    H.IsGenCliqueCoverOn (⋃ r : Fin t, J r) (List.ofFn C).flatten := by
  intro j hj
  obtain ⟨r, hjr⟩ := Set.mem_iUnion.mp hj
  obtain ⟨S, hS, hreq, hsub⟩ := hC r j hjr
  exact ⟨S, List.mem_flatten.mpr ⟨C r, List.mem_ofFn.mpr ⟨r, rfl⟩, hS⟩, hreq, hsub⟩

/-- A list `C` of subsets of `Fin n` is a **generalized clique cover** for `H` if every receiver
`j : Fin m` is covered by some `S ∈ C` with `H.req j ∈ S` and `S.erase (H.req j) ⊆ H.side j`. -/
def IsGenCliqueCover (H : GenIndexCoding n m) (C : List (Finset (Fin n))) : Prop :=
  ∀ j : Fin m, ∃ S ∈ C, H.req j ∈ S ∧ S.erase (H.req j) ⊆ H.side j

/-- Definitional unfolding of `GenIndexCoding.IsGenCliqueCover`. -/
lemma isGenCliqueCover_def (H : GenIndexCoding n m) (C : List (Finset (Fin n))) :
    H.IsGenCliqueCover C =
      ∀ j : Fin m, ∃ S ∈ C, H.req j ∈ S ∧ S.erase (H.req j) ⊆ H.side j := rfl

/-- Logical characterization of `GenIndexCoding.IsGenCliqueCover`. -/
@[grind =] theorem isGenCliqueCover_iff {H : GenIndexCoding n m} {C : List (Finset (Fin n))} :
    H.IsGenCliqueCover C ↔
      ∀ j : Fin m, ∃ S ∈ C, H.req j ∈ S ∧ S.erase (H.req j) ⊆ H.side j := .rfl

/-- A list `C` is a generalized clique cover for `H` if and only if it is a partial generalized
clique cover on `Set.univ`. -/
theorem isGenCliqueCover_iff_isGenCliqueCoverOn_univ {H : GenIndexCoding n m}
    {C : List (Finset (Fin n))} :
    H.IsGenCliqueCover C ↔ H.IsGenCliqueCoverOn Set.univ C := by
  simp only [isGenCliqueCover_iff, isGenCliqueCoverOn_iff, Set.mem_univ, forall_true_left]

/-- Concatenation of two partial covers whose covered receiver sets exhaust `Fin m` yields a
generalized clique cover for `H`. -/
theorem isGenCliqueCover_append_of_union {H : GenIndexCoding n m} {J₁ J₂ : Set (Fin m)}
    {C₁ C₂ : List (Finset (Fin n))} (huniv : J₁ ∪ J₂ = Set.univ)
    (h₁ : H.IsGenCliqueCoverOn J₁ C₁) (h₂ : H.IsGenCliqueCoverOn J₂ C₂) :
    H.IsGenCliqueCover (C₁ ++ C₂) := by
  rw [isGenCliqueCover_iff_isGenCliqueCoverOn_univ, ← huniv]
  exact h₁.append h₂

/-- The singleton list for any subset `V : Finset (Fin n)` partially covers all receivers
requesting symbols in `V`, with length `V.card`. -/
theorem isGenCliqueCoverOn_singleton_subset (H : GenIndexCoding n m) (V : Finset (Fin n)) :
    let C := V.toList.map fun i ↦ ({i} : Finset (Fin n))
    C.length = V.card ∧ H.IsGenCliqueCoverOn {j : Fin m | H.req j ∈ V} C := by
  dsimp only
  refine ⟨by simp, fun j hj ↦ ?_⟩
  refine ⟨{H.req j}, List.mem_map.mpr ⟨H.req j, Finset.mem_toList.mpr hj, rfl⟩,
    Finset.mem_singleton_self _, ?_⟩
  simp

/-- The full singleton cover on `Fin n` is a generalized clique cover for `H` of length `n`. -/
theorem isGenCliqueCover_singleton_univ (H : GenIndexCoding n m) :
    let C := List.ofFn fun i : Fin n ↦ ({i} : Finset (Fin n))
    C.length = n ∧ H.IsGenCliqueCover C := by
  dsimp only
  refine ⟨by simp, fun j ↦ ?_⟩
  refine ⟨{H.req j}, List.mem_ofFn.mpr ⟨H.req j, rfl⟩, Finset.mem_singleton_self _, ?_⟩
  simp

/-- The generalized clique-cover encoder associated to `C : List (Finset (Fin n))`, outputting
the XOR parity of `x` on each `C[i]`. -/
def genCliqueCoverEncoder (C : List (Finset (Fin n))) (x : Fin n → Bool) :
    Fin C.length → Bool :=
  fun i ↦ Digraph.xorBoolFinset C[i] x

/-- Definitional unfolding of `GenIndexCoding.genCliqueCoverEncoder`. -/
lemma genCliqueCoverEncoder_def (C : List (Finset (Fin n))) (x : Fin n → Bool) :
    genCliqueCoverEncoder C x = fun i ↦ Digraph.xorBoolFinset C[i] x := rfl

/-- Coordinatewise evaluation of `GenIndexCoding.genCliqueCoverEncoder`. -/
@[simp, grind =] theorem genCliqueCoverEncoder_apply (C : List (Finset (Fin n)))
    (x : Fin n → Bool) (i : Fin C.length) :
    genCliqueCoverEncoder C x i = Digraph.xorBoolFinset C[i] x := rfl

/-- A binary encoding `enc : (Fin n → Bool) → β` is a **generalized clique-cover index code**
for `H` if it factors through `genCliqueCoverEncoder C` via a bijection for some generalized
clique cover `C`. -/
def IsGenCliqueCoverIndexCode (H : GenIndexCoding n m) {β : Type*}
    (enc : (Fin n → Bool) → β) : Prop :=
  ∃ (C : List (Finset (Fin n))) (φ : (Fin C.length → Bool) ≃ β),
    H.IsGenCliqueCover C ∧ enc = φ ∘ genCliqueCoverEncoder C

/-- Definitional unfolding of `GenIndexCoding.IsGenCliqueCoverIndexCode`. -/
lemma isGenCliqueCoverIndexCode_def (H : GenIndexCoding n m) {β : Type*}
    (enc : (Fin n → Bool) → β) :
    H.IsGenCliqueCoverIndexCode enc =
      ∃ (C : List (Finset (Fin n))) (φ : (Fin C.length → Bool) ≃ β),
        H.IsGenCliqueCover C ∧ enc = φ ∘ genCliqueCoverEncoder C := rfl

/-- Logical characterization of `GenIndexCoding.IsGenCliqueCoverIndexCode`. -/
@[grind =] theorem isGenCliqueCoverIndexCode_iff {H : GenIndexCoding n m} {β : Type*}
    {enc : (Fin n → Bool) → β} :
    H.IsGenCliqueCoverIndexCode enc ↔
      ∃ (C : List (Finset (Fin n))) (φ : (Fin C.length → Bool) ≃ β),
        H.IsGenCliqueCover C ∧ enc = φ ∘ genCliqueCoverEncoder C := .rfl

/-- Every generalized clique-cover index code is a valid generalized index encoding. -/
theorem IsGenCliqueCoverIndexCode.isIndexEncoding {H : GenIndexCoding n m} {β : Type*}
    {enc : (Fin n → Bool) → β} (h : H.IsGenCliqueCoverIndexCode enc) :
    H.IsIndexEncoding enc := by
  obtain ⟨C, φ, hC, rfl⟩ := h
  intro j
  obtain ⟨S, hSC, hreqS, hsub⟩ := hC j
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hSC
  let i : Fin C.length := ⟨k, hk⟩
  refine ⟨fun p ↦ xor (φ.symm p.1 i)
      (Digraph.xorBoolFinset (C[i].erase (H.req j))
        (fun w ↦ if hw : w ∈ H.side j then p.2 ⟨w, hw⟩ else false)),
    fun x ↦ ?_⟩
  have hcongr : Digraph.xorBoolFinset (C[i].erase (H.req j))
      (fun w ↦ if hw : w ∈ H.side j
        then Set.domRestrict (H.side j : Set (Fin n)) x ⟨w, hw⟩ else false) =
      Digraph.xorBoolFinset (C[i].erase (H.req j)) x := by
    refine Digraph.xorBoolFinset_congr fun w hw ↦ ?_
    have hwside : w ∈ H.side j := hsub hw
    simp [hwside]
  dsimp only
  rw [hcongr]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, genCliqueCoverEncoder_apply]
  exact Digraph.xor_xorBoolFinset_erase hreqS x

/-- Unpacking a generalized clique-cover index code fixes `bitLength β = C.length`. -/
theorem IsGenCliqueCoverIndexCode.bitLength_eq {H : GenIndexCoding n m} {β : Type*} [Fintype β]
    {enc : (Fin n → Bool) → β} (h : H.IsGenCliqueCoverIndexCode enc) :
    ∃ (C : List (Finset (Fin n))) (φ : (Fin C.length → Bool) ≃ β),
      H.IsGenCliqueCover C ∧ enc = φ ∘ genCliqueCoverEncoder C ∧
      bitLength β = C.length := by
  obtain ⟨C, φ, hC, rfl⟩ := h
  exact ⟨C, φ, hC, rfl, (bitLength_congr φ.symm).trans (bitLength_fin_fun_bool C.length)⟩

/-- Every generalized clique cover `C` yields a generalized clique-cover index code of bit length
`C.length`. -/
theorem IsGenCliqueCover.exists_isGenCliqueCoverIndexCode {H : GenIndexCoding n m}
    {C : List (Finset (Fin n))} (hC : H.IsGenCliqueCover C) :
    H.IsGenCliqueCoverIndexCode (genCliqueCoverEncoder C) ∧
      H.IsIndexEncoding (genCliqueCoverEncoder C) ∧
      bitLength (Fin C.length → Bool) = C.length := by
  have hcc : H.IsGenCliqueCoverIndexCode (genCliqueCoverEncoder C) :=
    ⟨C, Equiv.refl _, hC, rfl⟩
  exact ⟨hcc, hcc.isIndexEncoding, bitLength_fin_fun_bool C.length⟩

end CliqueCovers

/-! ### 3. Generalized block cost and asymptotic rate -/

section CostAndRate

variable {n m : ℕ}

/-- The finite-block generalized index coding cost `β_t(H)`: minimum bit length of a valid
generalized index encoding for `H` over an alphabet of cardinality `2 ^ t`. -/
noncomputable def genBlockIndexCodingCost (H : GenIndexCoding n m) (t : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ (α : Type) (_ : Fintype α) (_ : Fintype.card α = 2 ^ t)
    (β : Type) (_ : Fintype β) (_ : Nonempty β) (enc : (Fin n → α) → β),
    H.IsIndexEncoding enc ∧ bitLength β ≤ k}

/-- Definitional unfolding of `GenIndexCoding.genBlockIndexCodingCost`. -/
lemma genBlockIndexCodingCost_def (H : GenIndexCoding n m) (t : ℕ) :
    H.genBlockIndexCodingCost t =
      sInf {k : ℕ | ∃ (α : Type) (_ : Fintype α) (_ : Fintype.card α = 2 ^ t)
        (β : Type) (_ : Fintype β) (_ : Nonempty β) (enc : (Fin n → α) → β),
        H.IsIndexEncoding enc ∧ bitLength β ≤ k} := rfl

private lemma exists_gen_fin_bool_encoding_trivial (H : GenIndexCoding n m) (t : ℕ) :
    ∃ enc : (Fin n → Fin t → Bool) → (Fin (t * n) → Bool), H.IsIndexEncoding enc := by
  let e : (Fin n → Fin t → Bool) ≃ (Fin (t * n) → Bool) :=
    (Equiv.curry (Fin n) (Fin t) Bool).symm.trans
      (Equiv.piCongrLeft' (fun _ ↦ Bool)
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm n t))))
  refine ⟨e, ?_⟩
  exact (isIndexEncoding_comp_equiv (Equiv.refl (Fin t → Bool)) e).mpr
    (H.isIndexEncoding_id (Fin t → Bool))

/-- Canonical binary formulation of `GenIndexCoding.genBlockIndexCodingCost`. -/
theorem genBlockIndexCodingCost_eq_sInf_fin_bool (H : GenIndexCoding n m) (t : ℕ) :
    H.genBlockIndexCodingCost t =
      sInf {k : ℕ | ∃ enc : (Fin n → Fin t → Bool) → (Fin k → Bool), H.IsIndexEncoding enc} := by
  rw [genBlockIndexCodingCost_def]
  congr 1
  ext k
  constructor
  · rintro ⟨α, _, hcard, β, _, _, enc, henc, hlen⟩
    have hcard_eq : Fintype.card α = Fintype.card (Fin t → Bool) := by simp [hcard]
    obtain ⟨e₁⟩ := Nonempty.intro (Fintype.equivOfCardEq hcard_eq)
    have hcardβ : Fintype.card β ≤ Fintype.card (Fin k → Bool) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact bitLength_le_iff.mp hlen
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcardβ
    have h1 : H.IsIndexEncoding (fun y : Fin n → Fin t → Bool ↦ enc (e₁.symm ∘ y)) :=
      (isIndexEncoding_comp_equiv e₁ (Equiv.refl β)).mpr henc
    exact ⟨f ∘ fun y ↦ enc (e₁.symm ∘ y), isIndexEncoding_comp_injective f.injective h1⟩
  · rintro ⟨enc, henc⟩
    exact ⟨Fin t → Bool, inferInstance, by simp, Fin k → Bool, inferInstance,
      ⟨fun _ ↦ false⟩, enc, henc, (bitLength_fin_fun_bool k).le⟩

/-- Characterization of `H.genBlockIndexCodingCost t ≤ k` via existence of a `k`-bit binary
generalized index encoding. -/
theorem genBlockIndexCodingCost_le_iff {H : GenIndexCoding n m} {t k : ℕ} :
    H.genBlockIndexCodingCost t ≤ k ↔
      ∃ enc : (Fin n → Fin t → Bool) → (Fin k → Bool), H.IsIndexEncoding enc := by
  rw [genBlockIndexCodingCost_eq_sInf_fin_bool]
  constructor
  · intro hle
    have hne : {r : ℕ | ∃ enc : (Fin n → Fin t → Bool) → (Fin r → Bool),
        H.IsIndexEncoding enc}.Nonempty :=
      ⟨t * n, exists_gen_fin_bool_encoding_trivial H t⟩
    obtain ⟨enc, henc⟩ := Nat.sInf_mem hne
    let pad : (Fin (sInf {r : ℕ | ∃ enc : (Fin n → Fin t → Bool) → (Fin r → Bool),
          H.IsIndexEncoding enc}) → Bool) → (Fin k → Bool) :=
      fun w i ↦ if hi : i.val < sInf {r : ℕ | ∃ enc : (Fin n → Fin t → Bool) → (Fin r → Bool),
        H.IsIndexEncoding enc} then w ⟨i.val, hi⟩ else false
    have hpad : Injective pad := by
      intro w₁ w₂ hw
      ext j
      have hj := congrFun hw (Fin.castLE hle j)
      simpa [pad, j.isLt] using hj
    exact ⟨pad ∘ enc, isIndexEncoding_comp_injective hpad henc⟩
  · exact fun h ↦ Nat.sInf_le h

/-- Every generalized instance admits a binary index encoding achieving
`H.genBlockIndexCodingCost t`. -/
theorem exists_isIndexEncoding_genBlockIndexCodingCost (H : GenIndexCoding n m) (t : ℕ) :
    ∃ enc : (Fin n → Fin t → Bool) → (Fin (H.genBlockIndexCodingCost t) → Bool),
      H.IsIndexEncoding enc :=
  genBlockIndexCodingCost_le_iff.mp le_rfl

/-- Trivial upper bound `β_t(H) ≤ t * n`. -/
theorem genBlockIndexCodingCost_le_mul (H : GenIndexCoding n m) (t : ℕ) :
    H.genBlockIndexCodingCost t ≤ t * n :=
  genBlockIndexCodingCost_le_iff.mpr (exists_gen_fin_bool_encoding_trivial H t)

/-- At `t = 0`, `β_0(H) = 0`. -/
@[simp] theorem genBlockIndexCodingCost_zero (H : GenIndexCoding n m) :
    H.genBlockIndexCodingCost 0 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using H.genBlockIndexCodingCost_le_mul 0)

/-- Global subadditivity of `t ↦ (H.genBlockIndexCodingCost t : ℝ)`. -/
theorem genBlockIndexCodingCost_subadditive (H : GenIndexCoding n m) :
    Subadditive (fun t ↦ (H.genBlockIndexCodingCost t : ℝ)) := by
  intro t₁ t₂
  obtain ⟨enc₁, h₁⟩ := H.exists_isIndexEncoding_genBlockIndexCodingCost t₁
  obtain ⟨enc₂, h₂⟩ := H.exists_isIndexEncoding_genBlockIndexCodingCost t₂
  let k₁ := H.genBlockIndexCodingCost t₁
  let k₂ := H.genBlockIndexCodingCost t₂
  let e_in : (Fin t₁ → Bool) × (Fin t₂ → Bool) ≃ (Fin (t₁ + t₂) → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin t₁) (Fin t₂) Bool).symm.trans
      (Equiv.piCongrLeft' (fun _ ↦ Bool) finSumFinEquiv)
  let e_out : (Fin k₁ → Bool) × (Fin k₂ → Bool) ≃ (Fin (k₁ + k₂) → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin k₁) (Fin k₂) Bool).symm.trans
      (Equiv.piCongrLeft' (fun _ ↦ Bool) finSumFinEquiv)
  have hprod := h₁.prod h₂
  have htrans := (isIndexEncoding_comp_equiv e_in e_out).mpr hprod
  have hle : H.genBlockIndexCodingCost (t₁ + t₂) ≤ k₁ + k₂ :=
    genBlockIndexCodingCost_le_iff.mpr ⟨_, htrans⟩
  dsimp only
  exact_mod_cast hle

/-- Positive-index subadditivity of `t ↦ (H.genBlockIndexCodingCost t : ℝ)`. -/
theorem genBlockIndexCodingCost_posSubadditive (H : GenIndexCoding n m) :
    Subadditive.PosSubadditive (fun t ↦ (H.genBlockIndexCodingCost t : ℝ)) :=
  Subadditive.posSubadditive H.genBlockIndexCodingCost_subadditive

/-- Any generalized clique cover `C` bounds the scalar cost `β₁(H) ≤ C.length`. -/
theorem IsGenCliqueCover.genBlockIndexCodingCost_one_le {H : GenIndexCoding n m}
    {C : List (Finset (Fin n))} (hC : H.IsGenCliqueCover C) :
    H.genBlockIndexCodingCost 1 ≤ C.length := by
  obtain ⟨-, henc, hlen⟩ := hC.exists_isGenCliqueCoverIndexCode
  rw [genBlockIndexCodingCost_def]
  exact Nat.sInf_le ⟨Bool, inferInstance, by simp, Fin C.length → Bool, inferInstance,
    ⟨fun _ ↦ false⟩, (fun x ↦ genCliqueCoverEncoder C x), henc, hlen.le⟩

/-- The asymptotic **generalized index coding rate** `β(H) = lim_{t → ∞} β_t(H) / t`. -/
noncomputable def genIndexCodingRate (H : GenIndexCoding n m) : ℝ :=
  (Subadditive.subadditive_posZeroExtend_iff.mpr H.genBlockIndexCodingCost_posSubadditive).lim

/-- Definitional unfolding of `GenIndexCoding.genIndexCodingRate`. -/
lemma genIndexCodingRate_def (H : GenIndexCoding n m) :
    H.genIndexCodingRate =
      (Subadditive.subadditive_posZeroExtend_iff.mpr
        H.genBlockIndexCodingCost_posSubadditive).lim := rfl

private lemma bddBelow_posZeroExtend_genCost (H : GenIndexCoding n m) :
    BddBelow (Set.range fun t : ℕ ↦
      Subadditive.posZeroExtend (fun k : ℕ ↦ (H.genBlockIndexCodingCost k : ℝ)) t / (t : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [Subadditive.posZeroExtend_of_pos _ ht]
    positivity

/-- Convergence `β_t(H) / t → β(H)` as `t → ∞`. -/
theorem tendsto_genBlockIndexCodingCost_div_genIndexCodingRate (H : GenIndexCoding n m) :
    Tendsto (fun t : ℕ ↦ (H.genBlockIndexCodingCost t : ℝ) / (t : ℝ))
      atTop (𝓝 H.genIndexCodingRate) := by
  have ha₀ :=
    Subadditive.subadditive_posZeroExtend_iff.mpr H.genBlockIndexCodingCost_posSubadditive
  exact (ha₀.tendsto_lim (bddBelow_posZeroExtend_genCost H)).congr'
    (Subadditive.posZeroExtend_div_eventuallyEq (fun k : ℕ ↦ (H.genBlockIndexCodingCost k : ℝ)))

/-- For every `t ≥ 1`, `β(H) ≤ β_t(H) / t`. -/
theorem genIndexCodingRate_le_genBlockIndexCodingCost_div (H : GenIndexCoding n m)
    {t : ℕ} (ht : 1 ≤ t) :
    H.genIndexCodingRate ≤ (H.genBlockIndexCodingCost t : ℝ) / (t : ℝ) := by
  have ha₀ :=
    Subadditive.subadditive_posZeroExtend_iff.mpr H.genBlockIndexCodingCost_posSubadditive
  simpa only [genIndexCodingRate_def, Subadditive.posZeroExtend_of_pos _ ht] using
    ha₀.lim_le_div (bddBelow_posZeroExtend_genCost H) (Nat.pos_iff_ne_zero.mp ht)

/-- Scalar upper bound `β(H) ≤ β₁(H)`. -/
theorem genIndexCodingRate_le_genBlockIndexCodingCost_one (H : GenIndexCoding n m) :
    H.genIndexCodingRate ≤ (H.genBlockIndexCodingCost 1 : ℝ) := by
  simpa using H.genIndexCodingRate_le_genBlockIndexCodingCost_div le_rfl

/-- Nonnegativity `0 ≤ β(H)`. -/
theorem genIndexCodingRate_nonneg (H : GenIndexCoding n m) : 0 ≤ H.genIndexCodingRate := by
  refine ge_of_tendsto H.tendsto_genBlockIndexCodingCost_div_genIndexCodingRate ?_
  filter_upwards with t
  positivity

/-- Trivial upper bound `β(H) ≤ n`. -/
theorem genIndexCodingRate_le_n (H : GenIndexCoding n m) : H.genIndexCodingRate ≤ (n : ℝ) := by
  have hbdd : ∀ t : ℕ, 1 ≤ t → 0 ≤ (H.genBlockIndexCodingCost t : ℝ) ∧
      (H.genBlockIndexCodingCost t : ℝ) ≤ (n : ℝ) * (t : ℝ) := by
    intro t _
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hmul : (H.genBlockIndexCodingCost t : ℝ) ≤ (t * n : ℕ) :=
      Nat.cast_le.mpr (H.genBlockIndexCodingCost_le_mul t)
    simpa [Nat.cast_mul, mul_comm] using hmul
  obtain ⟨L, hL_mem, hL_tend⟩ :=
    Subadditive.tendsto_div_of_pos H.genBlockIndexCodingCost_posSubadditive hbdd
  rw [tendsto_nhds_unique H.tendsto_genBlockIndexCodingCost_div_genIndexCodingRate hL_tend]
  exact hL_mem.2

/-- Every generalized clique cover `C` bounds `β(H) ≤ C.length`. -/
theorem IsGenCliqueCover.genIndexCodingRate_le {H : GenIndexCoding n m}
    {C : List (Finset (Fin n))} (hC : H.IsGenCliqueCover C) :
    H.genIndexCodingRate ≤ (C.length : ℝ) :=
  H.genIndexCodingRate_le_genBlockIndexCodingCost_one.trans
    (Nat.cast_le.mpr hC.genBlockIndexCodingCost_one_le)

end CostAndRate

/-! ### 4. Expanding sequences, BKL lower bound, and erratum witness -/

section ExpandingSequences

variable {n m : ℕ}

/-- A receiver sequence `s : Fin k → Fin m` is an **expanding sequence** for `H` (in the
repaired Blasiak–Kleinberg–Lubetzky sense) if for all `a < b`, receiver `s b` requests a symbol
distinct from `H.req (s a)` and absent from `H.side (s a)`. -/
def IsExpandingSeq (H : GenIndexCoding n m) {k : ℕ} (s : Fin k → Fin m) : Prop :=
  ∀ a b : Fin k, a < b → H.req (s b) ≠ H.req (s a) ∧ H.req (s b) ∉ H.side (s a)

/-- Definitional unfolding of `GenIndexCoding.IsExpandingSeq`. -/
lemma isExpandingSeq_def (H : GenIndexCoding n m) {k : ℕ} (s : Fin k → Fin m) :
    H.IsExpandingSeq s =
      ∀ a b : Fin k, a < b → H.req (s b) ≠ H.req (s a) ∧ H.req (s b) ∉ H.side (s a) := rfl

/-- Logical characterization of `GenIndexCoding.IsExpandingSeq`. -/
@[grind =] theorem isExpandingSeq_iff {H : GenIndexCoding n m} {k : ℕ} {s : Fin k → Fin m} :
    H.IsExpandingSeq s ↔
      ∀ a b : Fin k, a < b → H.req (s b) ≠ H.req (s a) ∧ H.req (s b) ∉ H.side (s a) := .rfl

/-- An expanding sequence requests pairwise distinct symbols (`H.req ∘ s` is injective). -/
theorem IsExpandingSeq.injective_req_comp {H : GenIndexCoding n m} {k : ℕ} {s : Fin k → Fin m}
    (hs : H.IsExpandingSeq s) : Injective (H.req ∘ s) := by
  intro a b hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd hab.symm (hs a b hlt).1
  · rfl
  · exact absurd hab (hs b a hgt).1

/-- Every expanding sequence for `H` has length at most `n`. -/
theorem IsExpandingSeq.card_le {H : GenIndexCoding n m} {k : ℕ} {s : Fin k → Fin m}
    (hs : H.IsExpandingSeq s) : k ≤ n := by
  simpa using Fintype.card_le_of_injective (H.req ∘ s) hs.injective_req_comp

/-- The maximum expanding-sequence size `MES(H)` of a generalized index coding instance `H`. -/
noncomputable def mes (H : GenIndexCoding n m) : ℕ :=
  sSup {k : ℕ | ∃ s : Fin k → Fin m, H.IsExpandingSeq s}

/-- Definitional unfolding of `GenIndexCoding.mes`. -/
lemma mes_def (H : GenIndexCoding n m) :
    H.mes = sSup {k : ℕ | ∃ s : Fin k → Fin m, H.IsExpandingSeq s} := rfl

private lemma bddAbove_expandingSeq (H : GenIndexCoding n m) :
    BddAbove {k : ℕ | ∃ s : Fin k → Fin m, H.IsExpandingSeq s} :=
  ⟨n, fun _ ⟨_, hs⟩ ↦ hs.card_le⟩

private lemma nonempty_expandingSeq (H : GenIndexCoding n m) :
    {k : ℕ | ∃ s : Fin k → Fin m, H.IsExpandingSeq s}.Nonempty :=
  ⟨0, Fin.elim0, fun a ↦ Fin.elim0 a⟩

/-- `MES(H) ≤ n`. -/
theorem mes_le (H : GenIndexCoding n m) : H.mes ≤ n :=
  csSup_le (nonempty_expandingSeq H) fun _ ⟨_, hs⟩ ↦ hs.card_le

/-- Every expanding sequence has length at most `H.mes`. -/
theorem IsExpandingSeq.card_le_mes {H : GenIndexCoding n m} {k : ℕ} {s : Fin k → Fin m}
    (hs : H.IsExpandingSeq s) : k ≤ H.mes :=
  le_csSup (bddAbove_expandingSeq H) ⟨s, hs⟩

/-- Attainment of `H.mes`: there exists an expanding sequence of length `H.mes`. -/
theorem exists_isExpandingSeq_mes (H : GenIndexCoding n m) :
    ∃ s : Fin H.mes → Fin m, H.IsExpandingSeq s :=
  Nat.sSup_mem (nonempty_expandingSeq H) (bddAbove_expandingSeq H)

/-- **Blasiak–Kleinberg–Lubetzky expanding-sequence lower bound (arbitrary alphabet bit-length
form)**: for a loopless generalized instance `H`, any expanding sequence of length `k` forces
`t * k ≤ bitLength β` for every valid index encoding over an alphabet of size `2 ^ t`. -/
theorem IsExpandingSeq.mul_card_le_bitLength {H : GenIndexCoding n m} (hloop : H.IsLoopless)
    {k : ℕ} {s : Fin k → Fin m} (hs : H.IsExpandingSeq s)
    {t : ℕ} {α β : Type*} [Fintype α] [Fintype β] (hcard : Fintype.card α = 2 ^ t)
    {enc : (Fin n → α) → β} (henc : H.IsIndexEncoding enc) :
    t * k ≤ bitLength β := by
  classical
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by rw [hcard]; positivity)
  let a₀ : α := Classical.arbitrary α
  let msg : (Fin k → α) → (Fin n → α) := fun u i ↦
    if hex : ∃ a : Fin k, H.req (s a) = i then u (Classical.choose hex) else a₀
  have hmsg_req : ∀ (u : Fin k → α) (a : Fin k), msg u (H.req (s a)) = u a := by
    intro u a
    have hex : ∃ b : Fin k, H.req (s b) = H.req (s a) := ⟨a, rfl⟩
    dsimp only [msg]
    rw [dite_eq_left hex]
    exact congrArg u (hs.injective_req_comp (Classical.choose_spec hex))
  have hinj : Injective (fun u : Fin k → α ↦ enc (msg u)) := by
    intro u₁ u₂ henc_eq
    have hfwd : ∀ r : ℕ, ∀ a : Fin k, a.val < r → u₁ a = u₂ a := by
      intro r
      induction r with
      | zero =>
        intro a ha
        omega
      | succ r ih =>
        intro a ha
        have hside : ∀ i ∈ H.side (s a), msg u₁ i = msg u₂ i := by
          intro i hi
          by_cases hex : ∃ b : Fin k, H.req (s b) = i
          · obtain ⟨b, hb⟩ := hex
            rcases lt_trichotomy a b with hab | rfl | hba
            · exact absurd (hb ▸ hi) (hs a b hab).2
            · exact absurd (hb ▸ hi) (hloop (s a))
            · have hb_lt : b.val < r := by
                have hba' : b.val < a.val := hba
                omega
              rw [← hb, hmsg_req u₁ b, hmsg_req u₂ b]
              exact ih b hb_lt
          · dsimp only [msg]
            rw [dite_eq_right hex, dite_eq_right hex]
        have hx_eq := henc.eq_of_eq_sideInfo henc_eq hside
        rwa [hmsg_req u₁ a, hmsg_req u₂ a] at hx_eq
    ext a
    exact hfwd k a a.isLt
  have hbit : bitLength (Fin k → α) ≤ bitLength β := bitLength_le_of_injective hinj
  have hk_bit : bitLength (Fin k → α) = t * k := by
    rw [bitLength_def, Fintype.card_fun, hcard, Fintype.card_fin, ← pow_mul]
    exact Nat.clog_pow 2 (t * k) one_lt_two
  exact hk_bit ▸ hbit

/-- **Blasiak–Kleinberg–Lubetzky expanding-sequence lower bound (finite-block cost form)**:
for a loopless generalized instance `H`, any expanding sequence of length `k` satisfies
`t * k ≤ β_t(H)`. -/
theorem IsExpandingSeq.mul_card_le_genBlockIndexCodingCost {H : GenIndexCoding n m}
    (hloop : H.IsLoopless) {k : ℕ} {s : Fin k → Fin m} (hs : H.IsExpandingSeq s) (t : ℕ) :
    t * k ≤ H.genBlockIndexCodingCost t := by
  rw [genBlockIndexCodingCost_def]
  refine le_csInf ?_ ?_
  · obtain ⟨enc, henc⟩ := exists_gen_fin_bool_encoding_trivial H t
    exact ⟨t * n, Fin t → Bool, inferInstance, by simp, Fin (t * n) → Bool, inferInstance,
      ⟨fun _ ↦ false⟩, enc, henc, (bitLength_fin_fun_bool _).le⟩
  · rintro r ⟨α, _, hcard, β, _, _, enc, henc, hlen⟩
    exact (hs.mul_card_le_bitLength hloop hcard henc).trans hlen

/-- **Blasiak–Kleinberg–Lubetzky expanding-sequence lower bound (rate form)**: for a loopless
generalized instance `H`, any expanding sequence of length `k` satisfies `k ≤ β(H)`. -/
theorem IsExpandingSeq.card_le_genIndexCodingRate {H : GenIndexCoding n m}
    (hloop : H.IsLoopless) {k : ℕ} {s : Fin k → Fin m} (hs : H.IsExpandingSeq s) :
    (k : ℝ) ≤ H.genIndexCodingRate := by
  refine ge_of_tendsto H.tendsto_genBlockIndexCodingCost_div_genIndexCodingRate ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [le_div_iff₀ ht_pos]
  exact_mod_cast (mul_comm k t).trans_le (hs.mul_card_le_genBlockIndexCodingCost hloop t)

/-- **Blasiak–Kleinberg–Lubetzky expanding-sequence lower bound**: for every loopless generalized
index coding instance `H`, `MES(H) ≤ β(H)`. -/
theorem mes_le_genIndexCodingRate {H : GenIndexCoding n m} (hloop : H.IsLoopless) :
    (H.mes : ℝ) ≤ H.genIndexCodingRate := by
  obtain ⟨s, hs⟩ := H.exists_isExpandingSeq_mes
  exact hs.card_le_genIndexCodingRate hloop

/-- Naive expanding-sequence predicate without requiring distinct requested symbols
`H.req (s b) ≠ H.req (s a)`: included solely to witness why distinct requests are necessary. -/
def IsNaiveExpandingSeq (H : GenIndexCoding n m) {k : ℕ} (s : Fin k → Fin m) : Prop :=
  ∀ a b : Fin k, a < b → H.req (s b) ∉ H.side (s a)

/-- Definitional unfolding of `GenIndexCoding.IsNaiveExpandingSeq`. -/
lemma isNaiveExpandingSeq_def (H : GenIndexCoding n m) {k : ℕ} (s : Fin k → Fin m) :
    H.IsNaiveExpandingSeq s = ∀ a b : Fin k, a < b → H.req (s b) ∉ H.side (s a) := rfl

/-- Logical characterization of `GenIndexCoding.IsNaiveExpandingSeq`. -/
@[grind =] theorem isNaiveExpandingSeq_iff {H : GenIndexCoding n m} {k : ℕ}
    {s : Fin k → Fin m} :
    H.IsNaiveExpandingSeq s ↔ ∀ a b : Fin k, a < b → H.req (s b) ∉ H.side (s a) := .rfl

/-- **Literal-`.tex` erratum witness**: on `(n, m) = (1, 2)` with `req = fun _ ↦ 0` and
`side = fun _ ↦ ∅`, the instance is loopless and full-demand, `id : Fin 2 → Fin 2` is a naive
expanding sequence of length `2`, yet `β(H) = 1 = MES(H) < 2`. -/
theorem exists_genIndexCoding_isNaiveExpandingSeq_gt_rate :
    ∃ (H : GenIndexCoding 1 2) (s : Fin 2 → Fin 2),
      H.IsLoopless ∧ H.HasFullDemand ∧ H.IsNaiveExpandingSeq s ∧
      H.genIndexCodingRate < 2 ∧ H.genIndexCodingRate = 1 ∧ H.mes = 1 := by
  let H : GenIndexCoding 1 2 := ⟨fun _ ↦ 0, fun _ ↦ ∅⟩
  let s : Fin 2 → Fin 2 := id
  have hloop : H.IsLoopless := by simp [H]
  have hfull : H.HasFullDemand := fun i ↦ ⟨0, Subsingleton.elim _ _⟩
  have hnaive : H.IsNaiveExpandingSeq s := by simp [isNaiveExpandingSeq_iff, H]
  have hmes_ge : 1 ≤ H.mes :=
    (show H.IsExpandingSeq (fun _ : Fin 1 ↦ (0 : Fin 2)) from
      fun a b hab ↦ absurd hab (by omega)).card_le_mes
  have hmes_eq : H.mes = 1 := le_antisymm H.mes_le hmes_ge
  have hrate_ge : (1 : ℝ) ≤ H.genIndexCodingRate := by
    simpa [hmes_eq] using H.mes_le_genIndexCodingRate hloop
  have hrate_le : H.genIndexCodingRate ≤ 1 := by simpa using H.genIndexCodingRate_le_n
  have hrate_eq : H.genIndexCodingRate = 1 := le_antisymm hrate_le hrate_ge
  exact ⟨H, s, hloop, hfull, hnaive, by linarith, hrate_eq, hmes_eq⟩

/-- **Looplessness sharpness witness**: if `H` is not loopless (`n = m = 1`, `req 0 = 0`,
`side 0 = {0}`), then `MES(H) = 1` while `β(H) = 0`. -/
theorem exists_not_isLoopless_mes_gt_genIndexCodingRate :
    ∃ H : GenIndexCoding 1 1,
      ¬ H.IsLoopless ∧ H.HasFullDemand ∧ H.mes = 1 ∧ H.genIndexCodingRate = 0 := by
  let H : GenIndexCoding 1 1 := ⟨fun _ ↦ 0, fun _ ↦ {0}⟩
  have hnloop : ¬ H.IsLoopless := by simp [H]
  have hfull : H.HasFullDemand := fun i ↦ ⟨0, Subsingleton.elim _ _⟩
  have hmes_ge : 1 ≤ H.mes :=
    (show H.IsExpandingSeq (fun _ : Fin 1 ↦ (0 : Fin 1)) from
      fun a b hab ↦ absurd hab (by omega)).card_le_mes
  have hmes_eq : H.mes = 1 := le_antisymm H.mes_le hmes_ge
  have hcost : ∀ t : ℕ, H.genBlockIndexCodingCost t = 0 := by
    intro t
    refine Nat.eq_zero_of_le_zero (genBlockIndexCodingCost_le_iff.mpr ?_)
    refine ⟨fun _ _ ↦ false, fun j ↦ ⟨fun p ↦ p.2 ⟨0, by simp [H]⟩, fun x ↦ ?_⟩⟩
    have hj : H.req j = 0 := Subsingleton.elim _ _
    simp [hj]
  have hrate_eq : H.genIndexCodingRate = 0 := by
    refine tendsto_nhds_unique H.tendsto_genBlockIndexCodingCost_div_genIndexCodingRate ?_
    simp [hcost]
  exact ⟨H, hnloop, hfull, hmes_eq, hrate_eq⟩

end ExpandingSequences

/-! ### 5. Standard-to-generalized bridge and active-symbol round reduction -/

section BridgeAndActiveDigraph

variable {n m : ℕ}

/-- Embed a standard side-information digraph `D : Digraph (Fin n)` into `GenIndexCoding n n`
with `req = id` and `side i = D.sideInfo i`. -/
noncomputable def ofDigraph (D : Digraph (Fin n)) : GenIndexCoding n n where
  req := id
  side := fun i ↦ by
    classical
    exact Finset.univ.filter fun j ↦ j ∈ D.sideInfo i

/-- Definitional unfolding of `GenIndexCoding.ofDigraph`. -/
lemma ofDigraph_def (D : Digraph (Fin n)) :
    ofDigraph D =
      { req := id
        side := fun i ↦ by
          classical
          exact Finset.univ.filter fun j ↦ j ∈ D.sideInfo i } := rfl

/-- Receiver `i` in `ofDigraph D` requests symbol `i`. -/
@[simp] theorem ofDigraph_req (D : Digraph (Fin n)) (i : Fin n) :
    (ofDigraph D).req i = i := rfl

/-- The side-information set of `i` in `ofDigraph D` coerces to `D.sideInfo i`. -/
theorem coe_side_ofDigraph (D : Digraph (Fin n)) (i : Fin n) :
    ((ofDigraph D).side i : Set (Fin n)) = D.sideInfo i := by
  classical
  ext j
  simp [ofDigraph_def]

/-- `ofDigraph D` is always loopless. -/
theorem isLoopless_ofDigraph (D : Digraph (Fin n)) : (ofDigraph D).IsLoopless := by
  intro i hi
  have hi' : i ∈ D.sideInfo i := (coe_side_ofDigraph D i) ▸ hi
  exact D.notMem_sideInfo_self i hi'

/-- `ofDigraph D` always has full demand. -/
theorem hasFullDemand_ofDigraph (D : Digraph (Fin n)) : (ofDigraph D).HasFullDemand :=
  surjective_id

/-- Valid index encodings of `ofDigraph D` coincide with those of `D`. -/
theorem isIndexEncoding_ofDigraph_iff {D : Digraph (Fin n)} {α β : Type*}
    {enc : (Fin n → α) → β} :
    (ofDigraph D).IsIndexEncoding enc ↔ D.IsIndexEncoding enc := by
  rw [isIndexEncoding_iff, Digraph.isIndexEncoding_iff]
  refine forall_congr' fun i ↦ ?_
  have hs : ((ofDigraph D).side i : Set (Fin n)) = D.sideInfo i := coe_side_ofDigraph D i
  refine ⟨fun ⟨dec, hdec⟩ ↦ ⟨fun p ↦ dec (p.1, fun u ↦ p.2 ⟨u.val,
      (Set.ext_iff.mp hs u.val).mp u.property⟩), fun x ↦ hdec x⟩,
    fun ⟨dec, hdec⟩ ↦ ⟨fun p ↦ dec (p.1, fun u ↦ p.2 ⟨u.val,
      (Set.ext_iff.mp hs u.val).mpr u.property⟩), fun x ↦ hdec x⟩⟩

/-- Finite-block costs coincide across `ofDigraph D` and `D`. -/
@[simp] theorem genBlockIndexCodingCost_ofDigraph (D : Digraph (Fin n)) (t : ℕ) :
    (ofDigraph D).genBlockIndexCodingCost t = D.blockIndexCodingCost t := by
  rw [genBlockIndexCodingCost_eq_sInf_fin_bool, D.blockIndexCodingCost_eq_sInf_fin_bool]
  simp only [isIndexEncoding_ofDigraph_iff]

/-- Asymptotic index coding rates coincide across `ofDigraph D` and `D`. -/
@[simp] theorem genIndexCodingRate_ofDigraph (D : Digraph (Fin n)) :
    (ofDigraph D).genIndexCodingRate = D.indexCodingRate := by
  refine tendsto_nhds_unique (ofDigraph D).tendsto_genBlockIndexCodingCost_div_genIndexCodingRate ?_
  simpa [genBlockIndexCodingCost_ofDigraph] using
    D.tendsto_blockIndexCodingCost_div_indexCodingRate

/-- The **active-symbol digraph** of a round on active symbols `V : Finset (Fin n)` with
representative receivers `rep : V → Fin m` (typically satisfying `H.req (rep u) = u.1`): an arc
`u → v` exists whenever `v.1 ∈ H.side (rep u)`. -/
def activeDigraph (H : GenIndexCoding n m) (V : Finset (Fin n)) (rep : V → Fin m) : Digraph V where
  Adj u v := v.val ∈ H.side (rep u)

/-- Definitional unfolding of `GenIndexCoding.activeDigraph`. -/
lemma activeDigraph_def (H : GenIndexCoding n m) (V : Finset (Fin n)) (rep : V → Fin m) :
    H.activeDigraph V rep = ⟨fun u v ↦ v.val ∈ H.side (rep u)⟩ := rfl

/-- Adjacency characterization for `GenIndexCoding.activeDigraph`. -/
@[simp, grind =] theorem activeDigraph_adj (H : GenIndexCoding n m) (V : Finset (Fin n))
    (rep : V → Fin m) (u v : V) :
    (H.activeDigraph V rep).Adj u v ↔ v.val ∈ H.side (rep u) := .rfl

/-- If `H` is loopless, then every active-symbol digraph `H.activeDigraph V rep` is loopless
when `H.req (rep u) = u.1` for all `u ∈ V`. -/
theorem isLoopless_activeDigraph {H : GenIndexCoding n m} (hloop : H.IsLoopless)
    (V : Finset (Fin n)) (rep : V → Fin m) (hrep : ∀ u : V, H.req (rep u) = u.val) :
    (H.activeDigraph V rep).IsLoopless := by
  intro u hu
  rw [activeDigraph_adj, ← hrep u] at hu
  exact hloop (rep u) hu

/-- Any acyclic induced subdigraph `S : Finset V` of `H.activeDigraph V rep` yields an
expanding sequence for `H` of length `S.card` (by reversing a topological ordering via `Fin.rev`).
-/
theorem activeDigraph_isAcyclic_induce_isExpandingSeq {H : GenIndexCoding n m}
    (V : Finset (Fin n)) (rep : V → Fin m) (hrep : ∀ u : V, H.req (rep u) = u.val)
    {S : Finset V} (hS : ((H.activeDigraph V rep).induce (S : Set V)).IsAcyclic) :
    ∃ s : Fin S.card → Fin m, H.IsExpandingSeq s := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hS
  let σ' : (S : Set V) ≃ Fin S.card := σ.trans (finCongr (Fintype.card_coe S))
  let s : Fin S.card → Fin m := fun a ↦ rep (σ'.symm a.rev).val
  refine ⟨s, fun a b hab ↦ ?_⟩
  let x : (S : Set V) := σ'.symm a.rev
  let y : (S : Set V) := σ'.symm b.rev
  have hrev_lt : b.rev < a.rev := Fin.rev_lt_rev.mpr hab
  have hne_xy : y ≠ x := by
    intro heq
    have hcongr : b.rev = a.rev := by simpa [x, y] using congrArg σ' heq
    exact hrev_lt.ne hcongr
  have hreq_ne : H.req (s b) ≠ H.req (s a) := by
    simp only [s, hrep]
    intro heq
    exact hne_xy (Subtype.ext (Subtype.ext heq))
  have hnot_side : H.req (s b) ∉ H.side (s a) := by
    intro hmem
    simp only [s, hrep] at hmem
    have hadj : ((H.activeDigraph V rep).induce (S : Set V)).Adj x y :=
      Digraph.induce_adj.mpr ((H.activeDigraph_adj V rep x.val y.val).mpr hmem)
    have hlt : σ x < σ y := hσ hadj
    have hlt' : a.rev < b.rev := by
      rw [Fin.lt_def] at hlt ⊢
      simpa [x, y, σ'] using hlt
    exact lt_asymm hrev_lt hlt'
  exact ⟨hreq_ne, hnot_side⟩

/-- Any acyclic induced subdigraph `S : Finset V` of `H.activeDigraph V rep` has size at
most `H.mes`. -/
theorem activeDigraph_isAcyclic_induce_card_le_mes {H : GenIndexCoding n m}
    (V : Finset (Fin n)) (rep : V → Fin m) (hrep : ∀ u : V, H.req (rep u) = u.val)
    {S : Finset V} (hS : ((H.activeDigraph V rep).induce (S : Set V)).IsAcyclic) :
    S.card ≤ H.mes := by
  obtain ⟨_, hs⟩ := activeDigraph_isAcyclic_induce_isExpandingSeq V rep hrep hS
  exact hs.card_le_mes

/-- Mapping a list of strict cliques covering `V` in `H.activeDigraph V rep` to `Fin n`
yields a partial generalized clique cover for `Set.range rep` of the same length. -/
theorem activeDigraph_cliqueList_isGenCliqueCoverOn {H : GenIndexCoding n m}
    (V : Finset (Fin n)) (rep : V → Fin m) (hrep : ∀ u : V, H.req (rep u) = u.val)
    (C₀ : List (Finset V))
    (hcl : ∀ K ∈ C₀, (H.activeDigraph V rep).toSimpleGraphStrict.IsClique (K : Set V))
    (hcov : ∀ u : V, ∃ K ∈ C₀, u ∈ K) :
    let C := C₀.map (Finset.image Subtype.val)
    C.length = C₀.length ∧ H.IsGenCliqueCoverOn (Set.range rep) C := by
  dsimp only
  refine ⟨List.length_map _, fun j hj ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hj
  obtain ⟨K, hKC, huK⟩ := hcov u
  refine ⟨K.image Subtype.val, List.mem_map.mpr ⟨K, hKC, rfl⟩, ?_, ?_⟩
  · rw [hrep u]
    exact Finset.mem_image_of_mem _ huK
  · intro w hw
    obtain ⟨hne, hwim⟩ := Finset.mem_erase.mp hw
    obtain ⟨v, hvK, rfl⟩ := Finset.mem_image.mp hwim
    have huv_ne : u ≠ v := fun heq ↦ hne (hrep u ▸ congrArg Subtype.val heq.symm)
    have hadj : (H.activeDigraph V rep).toSimpleGraphStrict.Adj u v :=
      hcl K hKC huK hvK huv_ne
    exact hadj.2.1

/-- Any `k`-clique cover of `(H.activeDigraph V rep).toSimpleGraphStrict` projects to a
partial generalized clique cover of length `k` on `Set.range rep`. -/
theorem isCliqueCoverable_activeDigraph_exists_isGenCliqueCoverOn {H : GenIndexCoding n m}
    (V : Finset (Fin n)) (rep : V → Fin m) (hrep : ∀ u : V, H.req (rep u) = u.val)
    {k : ℕ}
    (hcov : PaperLib.SimpleGraph.IsCliqueCoverable (H.activeDigraph V rep).toSimpleGraphStrict k) :
    ∃ C : List (Finset (Fin n)), C.length = k ∧ H.IsGenCliqueCoverOn (Set.range rep) C := by
  classical
  obtain ⟨P, hP⟩ :=
    (PaperLib.SimpleGraph.isCliqueCoverable_iff_exists_isCliquePartition _ k).mp hcov
  let C₀ : List (Finset V) := List.ofFn fun i : Fin k ↦ (P i).toFinset
  have hcl : ∀ K ∈ C₀, (H.activeDigraph V rep).toSimpleGraphStrict.IsClique (K : Set V) := by
    intro K hK
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hK
    simpa using hP.1 i
  have hcov₀ : ∀ u : V, ∃ K ∈ C₀, u ∈ K := by
    intro u
    have hu : u ∈ ⋃ i : Fin k, P i := hP.2.2 ▸ Set.mem_univ u
    obtain ⟨i, hui⟩ := Set.mem_iUnion.mp hu
    exact ⟨(P i).toFinset, List.mem_ofFn.mpr ⟨i, rfl⟩, Set.mem_toFinset.mpr hui⟩
  obtain ⟨hC_len, hC_cov⟩ := activeDigraph_cliqueList_isGenCliqueCoverOn V rep hrep C₀ hcl hcov₀
  exact ⟨C₀.map (Finset.image Subtype.val), hC_len.trans (by simp [C₀]), hC_cov⟩

end BridgeAndActiveDigraph

end GenIndexCoding
end InformationTheory

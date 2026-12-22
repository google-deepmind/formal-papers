module

public import PaperLib.Combinatorics.Permutation.SchubertPolynomial.GrassmannianPerm

/-!
# Rothe Diagrams, Essential Sets, and Grassmannian Rank Reduction

This module develops the theory of Rothe diagrams $D(w)$, southeast corners, and essential sets
$\mathrm{Ess}(w)$ for finitely supported permutations $w \in \mathcal{S}_{\mathbb{Z}}$. It proves
the bijection between $D(w)$ and the inversion set of $w$, the abstract essential-set sufficiency
theorem for 2D rank functions $r : \mathbb{Z} \to \mathbb{Z} \to \mathbb{N}$ (and in particular
for Bruhat order on $\mathcal{S}_{\mathbb{Z}}$), and the reduction of Grassmannian Schubert
conditions for `ofYoungDiagram lam` to 1D Grassmannian rank conditions and partition corners.

## Main definitions

- `PaperLib.Combinatorics.IntPerm.InRotheDiagram`, `rotheDiagram`,
  `rotheDiagramEquivInversionSet`: Rothe diagram $D(w)$ and its bijection with inversions.
- `PaperLib.Combinatorics.IntPerm.IsSoutheastCorner`, `InEssentialSet`, `essentialSet`:
  southeast corners and the finite essential set $\mathrm{Ess}(w)$.
- `PaperLib.Combinatorics.IntPerm.IsRankFunction`, `IsGrassmannianRankFunction`:
  abstract 2D and 1D rank functions.

## Main results

- `PaperLib.Combinatorics.IntPerm.inRotheDiagram_iff_not_exists_dot`, `finite_rotheDiagram`,
  `ncard_rotheDiagram_eq_length`, `card_rotheDiagram_Iic_eq_bruhatRank`,
  `isSoutheastCorner_iff_lt_and_le`, `finite_essentialSet`: dot-striking characterization,
  length identity, row-prefix count equal to $k_w(p, q)$, and essential-set finiteness.
- `PaperLib.Combinatorics.IntPerm.isRankFunction_bruhatRank`,
  `le_of_isRankFunction_of_inRotheDiagram`, `forall_bruhatRank_le_iff_forall_inEssentialSet`,
  `le_iff_forall_inEssentialSet`: sufficiency of essential-set inequalities for rank functions
  and Bruhat order.
- `PaperLib.Combinatorics.IntPerm.eq_zero_of_isGrassmannian_of_isSoutheastCorner`,
  `isSoutheastCorner_ofYoungDiagram_iff`, `inEssentialSet_ofYoungDiagram_iff`,
  `forall_le_ofYoungDiagram_iff_le_bound`, `forall_le_ofYoungDiagram_iff_corners`,
  `forall_bruhatRank_ofYoungDiagram_le_iff`: essential set and 1D rank-condition reduction for
  Grassmannian permutations `ofYoungDiagram lam`.

## References

- W. Fulton, *Flags, Schubert polynomials, degeneracy loci, and determinantal formulas*,
  Duke Math. J. 65 (1992), 381–420. DOI: 10.1215/s0012-7094-92-06516-1.
- S. Billey and M. Haiman, *Schubert Polynomials for the Classical Groups*,
  J. Amer. Math. Soc. 8 (1995), 443–482. DOI: 10.1090/s0894-0347-1995-1290232-1.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995. DOI: 10.1093/oso/9780198534891.001.0001.
- W. Fulton, *Young Tableaux*, Cambridge University Press, 1996.
  DOI: 10.1017/cbo9780511626241.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999.
  DOI: 10.1017/cbo9780511609589.
-/

public section

namespace PaperLib.Combinatorics.IntPerm

section RotheDiagram

/-- A box $(p, q) \in \mathbb{Z} \times \mathbb{Z}$ lies in the Rothe diagram of a permutation
$w \in \mathrm{Bij}(\mathbb{Z})$ if $q < w(p)$ and $p < w^{-1}(q)$, i.e., $(p, q)$ lies strictly
above the dot $(p, w(p))$ and strictly to the left of the dot $(w^{-1}(q), q)$. -/
@[expose] def InRotheDiagram (w : Equiv.Perm ℤ) (p q : ℤ) : Prop :=
  q < w p ∧ p < w.symm q

@[simp, grind =]
lemma inRotheDiagram_iff {w : Equiv.Perm ℤ} {p q : ℤ} :
    InRotheDiagram w p q ↔ q < w p ∧ p < w.symm q :=
  Iff.rfl

lemma inRotheDiagram_symm_iff {w : Equiv.Perm ℤ} {p q : ℤ} :
    InRotheDiagram w.symm q p ↔ InRotheDiagram w p q := by
  simp [and_comm]

/-- A box $(p, q)$ lies in the Rothe diagram of $w$ if and only if it is not struck out by any
dot $(a, w(a))$, where a dot strikes out all boxes weakly to its right in row $w(a)$ and weakly
below it in column $a$. -/
theorem inRotheDiagram_iff_not_exists_dot {w : Equiv.Perm ℤ} {p q : ℤ} :
    InRotheDiagram w p q ↔ ¬ ∃ a : ℤ, (a ≤ p ∧ w a = q) ∨ (a = p ∧ w a ≤ q) := by
  rw [inRotheDiagram_iff]
  refine ⟨fun ⟨hq, hp⟩ ⟨a, ha⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases ha with ⟨hap, rfl⟩ | ⟨rfl, hwa⟩
    · simp only [Equiv.symm_apply_apply] at hp
      omega
    · omega
  · refine ⟨?_, ?_⟩
    · by_contra hle
      exact h ⟨p, Or.inr ⟨rfl, not_lt.mp hle⟩⟩
    · by_contra hle
      exact h ⟨w.symm q, Or.inl ⟨not_lt.mp hle, w.apply_symm_apply q⟩⟩

lemma not_inRotheDiagram_one (p q : ℤ) : ¬ InRotheDiagram (1 : Equiv.Perm ℤ) p q := by
  change ¬ (q < p ∧ p < q)
  omega

lemma inRotheDiagram_simpleReflection (k : ℤ) :
    InRotheDiagram (simpleReflection k).val k k := by
  rw [inRotheDiagram_iff]
  simp only [coe_simpleReflection, Equiv.symm_swap, Equiv.swap_apply_left]
  omega

/-- Non-vacuity witness: there exists a permutation in $\mathcal{S}_{\mathbb{Z}}$ with a nonempty
Rothe diagram. -/
lemma exists_inRotheDiagram : ∃ w : symmZ, ∃ p q : ℤ, InRotheDiagram w.val p q :=
  ⟨simpleReflection 0, 0, 0, inRotheDiagram_simpleReflection 0⟩

/-- The Rothe diagram $D(w) = \{(p, q) \in \mathbb{Z} \times \mathbb{Z} \mid
q < w(p) \wedge p < w^{-1}(q)\}$ of a permutation $w \in \mathrm{Bij}(\mathbb{Z})$. -/
@[expose] def rotheDiagram (w : Equiv.Perm ℤ) : Set (ℤ × ℤ) :=
  {x : ℤ × ℤ | InRotheDiagram w x.1 x.2}

@[simp, grind =]
lemma mem_rotheDiagram_iff {w : Equiv.Perm ℤ} {x : ℤ × ℤ} :
    x ∈ rotheDiagram w ↔ InRotheDiagram w x.1 x.2 :=
  Iff.rfl

@[simp]
lemma rotheDiagram_one : rotheDiagram (1 : Equiv.Perm ℤ) = ∅ := by
  ext ⟨p, q⟩
  simp only [mem_rotheDiagram_iff, Set.mem_empty_iff_false, iff_false]
  exact not_inRotheDiagram_one p q

/-- The canonical bijection $(p, q) \mapsto (p, w^{-1}(q))$ between the Rothe diagram of $w$ and
the inversion set of $w$. -/
def rotheDiagramEquivInversionSet (w : Equiv.Perm ℤ) :
    rotheDiagram w ≃ inversionSet w where
  toFun x := ⟨(x.val.1, w.symm x.val.2), ⟨x.property.2, by simpa using x.property.1⟩⟩
  invFun y := ⟨(y.val.1, w y.val.2), ⟨y.property.2, by simpa using y.property.1⟩⟩
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp

@[simp, grind =]
lemma rotheDiagramEquivInversionSet_apply (w : Equiv.Perm ℤ) (x : rotheDiagram w) :
    (rotheDiagramEquivInversionSet w x).val = (x.val.1, w.symm x.val.2) := by
  rfl

@[simp, grind =]
lemma rotheDiagramEquivInversionSet_symm_apply (w : Equiv.Perm ℤ) (y : inversionSet w) :
    ((rotheDiagramEquivInversionSet w).symm y).val = (y.val.1, w y.val.2) := by
  rfl

/-- For any finitely supported permutation $w \in \mathcal{S}_{\mathbb{Z}}$, its Rothe diagram is
finite. -/
theorem finite_rotheDiagram {w : Equiv.Perm ℤ} (hw : w ∈ symmZ) :
    (rotheDiagram w).Finite := by
  have : Finite (inversionSet w) := (finite_inversionSet hw).to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (rotheDiagramEquivInversionSet w).symm)

lemma fst_mem_Icc_of_inRotheDiagram {w : Equiv.Perm ℤ} {n : ℕ}
    (hn : ∀ i : ℤ, i ∉ Set.Icc (-(n : ℤ)) (n : ℤ) → w i = i) {p q : ℤ}
    (hpq : InRotheDiagram w p q) :
    p ∈ Set.Icc (-(n : ℤ)) (n : ℤ) := by
  by_contra hnot
  have hfixp : w p = p := hn p hnot
  rw [Set.mem_Icc] at hnot
  have h1 := hpq.1
  have h2 := hpq.2
  by_cases hj : w.symm q ∈ Set.Icc (-(n : ℤ)) (n : ℤ)
  · have hjB := Set.mem_Icc.mp hj
    have hwjB := Set.mem_Icc.mp (apply_mem_of_forall_notMem_apply_eq_self hn hj)
    rw [w.apply_symm_apply] at hwjB
    omega
  · have hfixj : w (w.symm q) = w.symm q := hn (w.symm q) hj
    rw [w.apply_symm_apply] at hfixj
    omega

lemma snd_mem_Icc_of_inRotheDiagram {w : Equiv.Perm ℤ} {n : ℕ}
    (hn : ∀ i : ℤ, i ∉ Set.Icc (-(n : ℤ)) (n : ℤ) → w i = i) {p q : ℤ}
    (hpq : InRotheDiagram w p q) :
    q ∈ Set.Icc (-(n : ℤ)) (n : ℤ) := by
  have hp : p ∈ Set.Icc (-(n : ℤ)) (n : ℤ) := fst_mem_Icc_of_inRotheDiagram hn hpq
  by_contra hnot
  have hsymmq : w.symm q = q := inv_apply_eq_self_of_apply_eq_self w (hn q hnot)
  have hwpB := Set.mem_Icc.mp (apply_mem_of_forall_notMem_apply_eq_self hn hp)
  have hpB := Set.mem_Icc.mp hp
  rw [Set.mem_Icc] at hnot
  have h1 := hpq.1
  have h2 := hpq.2
  omega

/-- The number of boxes in the Rothe diagram of $w$ equals its Coxeter length $\ell(w)$. -/
theorem ncard_rotheDiagram_eq_length (w : Equiv.Perm ℤ) :
    (rotheDiagram w).ncard = length w := by
  rw [length_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (rotheDiagramEquivInversionSet w)

lemma setOf_inRotheDiagram_le_eq_bruhatRankSet {w : Equiv.Perm ℤ} {p q : ℤ}
    (hp : p < w.symm q) :
    {a : ℤ | a ≤ p ∧ InRotheDiagram w a q} = bruhatRankSet w p q := by
  ext a
  simp only [Set.mem_ofPred_eq, inRotheDiagram_iff, mem_bruhatRankSet_iff]
  exact ⟨fun ⟨hap, hqa, _⟩ ↦ ⟨hap, hqa⟩, fun ⟨hap, hqa⟩ ↦ ⟨hap, hqa, by omega⟩⟩

/-- Whenever $p < w^{-1}(q)$, the number of boxes $(a, q)$ in row $q$ of the Rothe diagram of $w$
with $a \le p$ equals the Bruhat rank $k_w(p, q)$. -/
theorem card_rotheDiagram_Iic_eq_bruhatRank {w : Equiv.Perm ℤ} {p q : ℤ}
    (hp : p < w.symm q) :
    {a : ℤ | a ≤ p ∧ InRotheDiagram w a q}.ncard = bruhatRank w p q := by
  rw [setOf_inRotheDiagram_le_eq_bruhatRankSet hp, bruhatRank_def]

lemma card_rotheDiagram_Iic_eq_bruhatRank_of_inRotheDiagram {w : Equiv.Perm ℤ} {p q : ℤ}
    (h : InRotheDiagram w p q) :
    {a : ℤ | a ≤ p ∧ InRotheDiagram w a q}.ncard = bruhatRank w p q :=
  card_rotheDiagram_Iic_eq_bruhatRank h.2

end RotheDiagram

section EssentialSet

/-- A box $(p, q) \in \mathbb{Z} \times \mathbb{Z}$ is a southeast corner of the Rothe diagram of
$w$ if $(p, q) \in D(w)$ while neither $(p + 1, q)$ nor $(p, q + 1)$ lies in $D(w)$. -/
@[expose] def IsSoutheastCorner (w : Equiv.Perm ℤ) (p q : ℤ) : Prop :=
  InRotheDiagram w p q ∧ ¬ InRotheDiagram w (p + 1) q ∧ ¬ InRotheDiagram w p (q + 1)

@[grind =]
lemma isSoutheastCorner_iff {w : Equiv.Perm ℤ} {p q : ℤ} :
    IsSoutheastCorner w p q ↔
      InRotheDiagram w p q ∧ ¬ InRotheDiagram w (p + 1) q ∧ ¬ InRotheDiagram w p (q + 1) :=
  Iff.rfl

/-- Algebraic characterization of southeast corners of the Rothe diagram of $w$: $(p, q)$ is a
southeast corner of $D(w)$ if and only if $w(p) > q \ge w(p + 1)$ and
$w^{-1}(q) > p \ge w^{-1}(q + 1)$. -/
theorem isSoutheastCorner_iff_lt_and_le {w : Equiv.Perm ℤ} {p q : ℤ} :
    IsSoutheastCorner w p q ↔
      q < w p ∧ w (p + 1) ≤ q ∧ p < w.symm q ∧ w.symm (q + 1) ≤ p := by
  simp only [isSoutheastCorner_iff, inRotheDiagram_iff]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨h1, ?_, h2, ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h3⟩, fun ⟨h5, _⟩ ↦ by omega, fun ⟨_, h6⟩ ↦ by omega⟩⟩
  · by_contra hlt
    have hlt' : q < w (p + 1) := not_le.mp hlt
    rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr h2) with heq | hlt2
    · have hq : w (p + 1) = q := by rw [heq, w.apply_symm_apply]
      omega
    · exact h3 ⟨hlt', hlt2⟩
  · by_contra hlt
    have hlt' : p < w.symm (q + 1) := not_le.mp hlt
    rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr h1) with heq | hlt2
    · have hp : w.symm (q + 1) = p := by rw [heq, w.symm_apply_apply]
      omega
    · exact h4 ⟨hlt2, hlt'⟩

lemma isSoutheastCorner_symm_iff {w : Equiv.Perm ℤ} {p q : ℤ} :
    IsSoutheastCorner w.symm q p ↔ IsSoutheastCorner w p q := by
  simp only [isSoutheastCorner_iff, inRotheDiagram_symm_iff]
  tauto

lemma not_isSoutheastCorner_one (p q : ℤ) :
    ¬ IsSoutheastCorner (1 : Equiv.Perm ℤ) p q :=
  fun h ↦ not_inRotheDiagram_one p q h.1

lemma isSoutheastCorner_simpleReflection (k : ℤ) :
    IsSoutheastCorner (simpleReflection k).val k k := by
  rw [isSoutheastCorner_iff_lt_and_le]
  simp only [coe_simpleReflection, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
  omega

/-- Non-vacuity witness: there exists a permutation in $\mathcal{S}_{\mathbb{Z}}$ with a southeast
corner. -/
lemma exists_isSoutheastCorner :
    ∃ w : symmZ, ∃ p q : ℤ, IsSoutheastCorner w.val p q :=
  ⟨simpleReflection 0, 0, 0, isSoutheastCorner_simpleReflection 0⟩

/-- A triple $(k, p, q) \in \mathbb{N} \times \mathbb{Z} \times \mathbb{Z}$ lies in the
essential set of a permutation $w$ if $(p, q)$ is a southeast corner of $D(w)$ and
$k = k_w(p, q)$. -/
@[expose] def InEssentialSet (w : Equiv.Perm ℤ) (k : ℕ) (p q : ℤ) : Prop :=
  IsSoutheastCorner w p q ∧ k = bruhatRank w p q

@[simp, grind =]
lemma inEssentialSet_iff {w : Equiv.Perm ℤ} {k : ℕ} {p q : ℤ} :
    InEssentialSet w k p q ↔ IsSoutheastCorner w p q ∧ k = bruhatRank w p q :=
  Iff.rfl

lemma not_inEssentialSet_one (k : ℕ) (p q : ℤ) :
    ¬ InEssentialSet (1 : Equiv.Perm ℤ) k p q :=
  fun h ↦ not_isSoutheastCorner_one p q h.1

lemma inEssentialSet_simpleReflection (k : ℤ) :
    InEssentialSet (simpleReflection k).val 1 k k := by
  refine ⟨isSoutheastCorner_simpleReflection k, ?_⟩
  rw [bruhatRank_simpleReflection]
  simp

/-- Non-vacuity witness: there exists a permutation in $\mathcal{S}_{\mathbb{Z}}$ with a nonempty
essential set. -/
lemma exists_inEssentialSet :
    ∃ w : symmZ, ∃ k : ℕ, ∃ p q : ℤ, InEssentialSet w.val k p q :=
  ⟨simpleReflection 0, 1, 0, 0, inEssentialSet_simpleReflection 0⟩

/-- The essential set $\mathrm{Ess}(w) \subseteq \mathbb{N} \times \mathbb{Z} \times \mathbb{Z}$
of a permutation $w \in \mathcal{S}_{\mathbb{Z}}$. -/
@[expose] def essentialSet (w : symmZ) : Set (ℕ × ℤ × ℤ) :=
  {x : ℕ × ℤ × ℤ | InEssentialSet w.val x.1 x.2.1 x.2.2}

@[simp, grind =]
lemma mem_essentialSet_iff {w : symmZ} {x : ℕ × ℤ × ℤ} :
    x ∈ essentialSet w ↔ InEssentialSet w.val x.1 x.2.1 x.2.2 :=
  Iff.rfl

/-- The essential set of any $w \in \mathcal{S}_{\mathbb{Z}}$ is finite. -/
theorem finite_essentialSet (w : symmZ) : (essentialSet w).Finite := by
  refine ((finite_rotheDiagram w.property).image fun p : ℤ × ℤ ↦
      (bruhatRank w.val p.1 p.2, p)).subset ?_
  rintro ⟨k, p, q⟩ ⟨hcorner, hk⟩
  exact ⟨(p, q), hcorner.1, Prod.ext hk.symm rfl⟩

/-- A discrete 2D rank function $r : \mathbb{Z} \to \mathbb{Z} \to \mathbb{N}$ satisfying the
base bound $r(p, q) \ge (p - q)_+$ and the 1-Lipschitz monotonicity steps in $p$ and $q$. -/
@[expose] def IsRankFunction (r : ℤ → ℤ → ℕ) : Prop :=
  (∀ p q : ℤ, (p - q).toNat ≤ r p q) ∧
    (∀ p q : ℤ, r p q ≤ r (p + 1) q) ∧
    (∀ p q : ℤ, r (p + 1) q ≤ r p q + 1) ∧
    (∀ p q : ℤ, r p (q + 1) ≤ r p q) ∧
    (∀ p q : ℤ, r p q ≤ r p (q + 1) + 1)

@[grind =]
lemma isRankFunction_iff {r : ℤ → ℤ → ℕ} :
    IsRankFunction r ↔
      (∀ p q : ℤ, (p - q).toNat ≤ r p q) ∧
        (∀ p q : ℤ, r p q ≤ r (p + 1) q) ∧
        (∀ p q : ℤ, r (p + 1) q ≤ r p q + 1) ∧
        (∀ p q : ℤ, r p (q + 1) ≤ r p q) ∧
        (∀ p q : ℤ, r p q ≤ r p (q + 1) + 1) :=
  Iff.rfl

/-- For every permutation $v \in \mathcal{S}_{\mathbb{Z}}$, its Bruhat rank function $k_v$
satisfies `IsRankFunction (bruhatRank v)`. -/
theorem isRankFunction_bruhatRank {v : Equiv.Perm ℤ} (hv : v ∈ symmZ) :
    IsRankFunction (bruhatRank v) := by
  refine ⟨fun p q ↦ by rw [← bruhatRank_one]; exact bruhatRank_one_le hv p q,
    fun p q ↦ ?_, fun p q ↦ ?_, fun p q ↦ ?_, fun p q ↦ ?_⟩
  · have h := bruhatRank_step_left hv (p + 1) q
    simp only [add_sub_cancel_right] at h
    split_ifs at h <;> omega
  · have h := bruhatRank_step_left hv (p + 1) q
    simp only [add_sub_cancel_right] at h
    split_ifs at h <;> omega
  · have h := bruhatRank_step_right hv p q
    split_ifs at h <;> omega
  · have h := bruhatRank_step_right hv p q
    split_ifs at h <;> omega

/-- Non-vacuity witness: there exists a function satisfying `IsRankFunction`. -/
lemma exists_isRankFunction : ∃ r : ℤ → ℤ → ℕ, IsRankFunction r :=
  ⟨bruhatRank (simpleReflection 0).val, isRankFunction_bruhatRank (simpleReflection 0).property⟩

/-- Non-tautology witness: the identically zero function does not satisfy `IsRankFunction`. -/
lemma not_isRankFunction_zero : ¬ IsRankFunction (fun _ _ ↦ 0) := by
  rw [isRankFunction_iff]
  intro ⟨h, _⟩
  have h1 := h 1 0
  omega

/-- If a rank function $r$ satisfies $r(p, q) \ge k$ on the essential set of
$w \in \mathcal{S}_{\mathbb{Z}}$, then $r(p, q) \ge k_w(p, q)$ on the entire Rothe diagram
$D(w)$. -/
theorem le_of_isRankFunction_of_inRotheDiagram {w : Equiv.Perm ℤ} (hw : w ∈ symmZ)
    {r : ℤ → ℤ → ℕ} (hr : IsRankFunction r)
    (hess : ∀ k p q, InEssentialSet w k p q → k ≤ r p q)
    {p q : ℤ} (hpq : InRotheDiagram w p q) :
    bruhatRank w p q ≤ r p q := by
  obtain ⟨n, _, hn⟩ := exists_pos_forall_apply_eq_self_of_mem_symmZ hw
  obtain ⟨_, _, hr_p_step, hr_q_mono, _⟩ := hr
  suffices h : ∀ (m : ℕ) (p' q' : ℤ), InRotheDiagram w p' q' →
      (2 * (n : ℤ) - (p' + q')).toNat = m → bruhatRank w p' q' ≤ r p' q' from
    h (2 * (n : ℤ) - (p + q)).toNat p q hpq rfl
  intro m
  induction m with
  | zero =>
    intro p' q' hpq' hm
    have hpB := Set.mem_Icc.mp (fst_mem_Icc_of_inRotheDiagram hn hpq')
    have hqB := Set.mem_Icc.mp (snd_mem_Icc_of_inRotheDiagram hn hpq')
    by_cases hcorner : IsSoutheastCorner w p' q'
    · exact hess (bruhatRank w p' q') p' q' ⟨hcorner, rfl⟩
    · rw [isSoutheastCorner_iff, not_and_or, not_and_or, not_not, not_not] at hcorner
      rcases hcorner with hnot | hp1 | hq1
      · exact False.elim (hnot hpq')
      · have hm1 := Set.mem_Icc.mp (fst_mem_Icc_of_inRotheDiagram hn hp1)
        omega
      · have hm2 := Set.mem_Icc.mp (snd_mem_Icc_of_inRotheDiagram hn hq1)
        omega
  | succ m ih =>
    intro p' q' hpq' hm
    by_cases hcorner : IsSoutheastCorner w p' q'
    · exact hess (bruhatRank w p' q') p' q' ⟨hcorner, rfl⟩
    · rw [isSoutheastCorner_iff, not_and_or, not_and_or, not_not, not_not] at hcorner
      rcases hcorner with hnot | hp1 | hq1
      · exact False.elim (hnot hpq')
      · have hm1 := Set.mem_Icc.mp (fst_mem_Icc_of_inRotheDiagram hn hp1)
        have hm2 := Set.mem_Icc.mp (snd_mem_Icc_of_inRotheDiagram hn hp1)
        have hih := ih (p' + 1) q' hp1 (by omega)
        have hstep := bruhatRank_step_left hw (p' + 1) q'
        simp only [add_sub_cancel_right] at hstep
        have hp1_lt := hp1.1
        have hrstep := hr_p_step p' q'
        split_ifs at hstep
        omega
      · have hm1 := Set.mem_Icc.mp (fst_mem_Icc_of_inRotheDiagram hn hq1)
        have hm2 := Set.mem_Icc.mp (snd_mem_Icc_of_inRotheDiagram hn hq1)
        have hih := ih p' (q' + 1) hq1 (by omega)
        have hstep := bruhatRank_step_right hw p' q'
        have hq1_lt := hq1.2
        have hrmono := hr_q_mono p' q'
        split_ifs at hstep <;> omega

private lemma bruhatRank_eq_bruhatRank_one_of_forall_le_symm_apply_eq {w : Equiv.Perm ℤ} {q : ℤ}
    (hfix : ∀ b ≤ q, w.symm b = b) (p : ℤ) :
    bruhatRank w p q = bruhatRank (1 : Equiv.Perm ℤ) p q := by
  rw [bruhatRank_def, bruhatRank_def]
  congr 1; ext a
  simp only [mem_bruhatRankSet_iff, Equiv.Perm.coe_one, id_eq]
  refine and_congr_right fun _ ↦ ⟨fun hqa ↦ ?_, fun hqa ↦ ?_⟩
  · by_contra hle
    have hwa : w a = a := by simpa using (congr_arg w (hfix a (not_lt.mp hle))).symm
    omega
  · by_contra hle
    have ha : a = w a := by simpa using hfix (w a) (not_lt.mp hle)
    omega

/-- Essential-set sufficiency theorem: for any $w \in \mathcal{S}_{\mathbb{Z}}$ and any rank
function $r : \mathbb{Z} \to \mathbb{Z} \to \mathbb{N}$, $r(p, q) \ge k_w(p, q)$ holds for all
$(p, q) \in \mathbb{Z} \times \mathbb{Z}$ if and only if $r(p, q) \ge k$ holds for all
$(k, p, q) \in \mathrm{Ess}(w)$. -/
theorem forall_bruhatRank_le_iff_forall_inEssentialSet {w : Equiv.Perm ℤ} (hw : w ∈ symmZ)
    {r : ℤ → ℤ → ℕ} (hr : IsRankFunction r) :
    (∀ p q : ℤ, bruhatRank w p q ≤ r p q) ↔
      ∀ k p q, InEssentialSet w k p q → k ≤ r p q := by
  refine ⟨fun h k p q ⟨_, hk⟩ ↦ hk ▸ h p q, fun hess p q ↦ ?_⟩
  obtain ⟨n, _, hn⟩ := exists_pos_forall_apply_eq_self_of_mem_symmZ hw
  have ⟨hr_base, hr_p_mono, _, _, hr_q_step⟩ := hr
  suffices h : ∀ (m : ℕ) (p' q' : ℤ),
      (p' + n + 1).toNat + (q' + n + 1).toNat = m → bruhatRank w p' q' ≤ r p' q' from
    h ((p + n + 1).toNat + (q + n + 1).toNat) p q rfl
  intro m
  induction m with
  | zero =>
    intro p' q' hm
    have hp' : p' ≤ -(n : ℤ) - 1 := by omega
    have hfix : ∀ a ≤ p', w a = a := fun a ha ↦ hn a (by rw [Set.mem_Icc]; omega)
    rw [bruhatRank_eq_bruhatRank_one_of_forall_le_apply_eq hfix, bruhatRank_one]
    exact hr_base p' q'
  | succ m ih =>
    intro p' q' hm
    by_cases hp' : p' ≤ -(n : ℤ) - 1
    · have hfix : ∀ a ≤ p', w a = a := fun a ha ↦ hn a (by rw [Set.mem_Icc]; omega)
      rw [bruhatRank_eq_bruhatRank_one_of_forall_le_apply_eq hfix, bruhatRank_one]
      exact hr_base p' q'
    · by_cases hq' : q' ≤ -(n : ℤ) - 1
      · have hfix : ∀ b ≤ q', w.symm b = b := fun b hb ↦
          inv_apply_eq_self_of_apply_eq_self w (hn b (by rw [Set.mem_Icc]; omega))
        rw [bruhatRank_eq_bruhatRank_one_of_forall_le_symm_apply_eq hfix, bruhatRank_one]
        exact hr_base p' q'
      · by_cases hrothe : InRotheDiagram w p' q'
        · exact le_of_isRankFunction_of_inRotheDiagram hw hr hess hrothe
        · rw [inRotheDiagram_iff, not_and_or, not_lt, not_lt] at hrothe
          rcases hrothe with hwp | hsymm
          · have hih := ih (p' - 1) q' (by omega)
            have hstep := bruhatRank_step_left hw p' q'
            have hrmono := hr_p_mono (p' - 1) q'
            simp only [sub_add_cancel] at hrmono
            split_ifs at hstep <;> omega
          · have hih := ih p' (q' - 1) (by omega)
            have hstep := bruhatRank_step_right hw p' (q' - 1)
            simp only [sub_add_cancel] at hstep
            have hrstep := hr_q_step p' (q' - 1)
            simp only [sub_add_cancel] at hrstep
            split_ifs at hstep <;> omega

/-- Bruhat order $w \le v$ on $\mathcal{S}_{\mathbb{Z}}$ is determined by the essential set of
$w$: $w \le v$ if and only if $k_v(p, q) \ge k$ for all $(k, p, q) \in \mathrm{Ess}(w)$. -/
theorem le_iff_forall_inEssentialSet {w v : symmZ} :
    w ≤ v ↔ ∀ k p q, InEssentialSet w.val k p q → k ≤ bruhatRank v.val p q :=
  forall_bruhatRank_le_iff_forall_inEssentialSet w.property (isRankFunction_bruhatRank v.property)

end EssentialSet

section GrassmannianEssentialSet

/-- Every southeast corner $(p, q)$ of a Grassmannian permutation $w$ lies in column $p = 0$. -/
theorem eq_zero_of_isGrassmannian_of_isSoutheastCorner {w : Equiv.Perm ℤ} (hw : IsGrassmannian w)
    {p q : ℤ} (h : IsSoutheastCorner w p q) : p = 0 := by
  rw [isSoutheastCorner_iff_lt_and_le] at h
  by_contra hp
  have hlt : w p < w (p + 1) := hw p hp
  omega

private lemma ofYoungDiagram_symm_apply_sub_add_one (lam : YoungDiagram) {k : ℕ} (hk : 1 ≤ k) :
    (ofYoungDiagram lam).val.symm ((lam.rowLen (k - 1) : ℤ) - k + 1) = 1 - (k : ℤ) := by
  apply (ofYoungDiagram lam).val.injective
  rw [Equiv.apply_symm_apply, ofYoungDiagram_apply_nonpos lam (by omega)]
  have hidx : (-(1 - (k : ℤ))).toNat = k - 1 := by omega
  rw [hidx]
  omega

private lemma pos_ofYoungDiagram_symm_apply_iff (lam : YoungDiagram) {k : ℕ} (hk : 1 ≤ k) :
    0 < (ofYoungDiagram lam).val.symm ((lam.rowLen (k - 1) : ℤ) - k) ↔
      lam.rowLen k < lam.rowLen (k - 1) := by
  let w := (ofYoungDiagram lam).val
  let q : ℤ := (lam.rowLen (k - 1) : ℤ) - k
  refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
  · have hle : lam.rowLen k ≤ lam.rowLen (k - 1) := lam.rowLen_anti (k - 1) k (by omega)
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      have hw : w (-(k : ℤ)) = q := by
        rw [ofYoungDiagram_apply_nonpos lam (by omega)]
        have hidx : (- -(k : ℤ)).toNat = k := by omega
        rw [hidx, heq]
        omega
      have hsymm : w.symm q = -(k : ℤ) := by rw [← hw, w.symm_apply_apply]
      change 0 < w.symm q at hpos
      omega
    · exact hlt
  · by_contra hle
    have ha0 : w.symm q ≤ 0 := not_lt.mp hle
    have hwa := ofYoungDiagram_apply_nonpos lam ha0
    rw [w.apply_symm_apply] at hwa
    let j : ℕ := (-w.symm q).toNat
    have hj : (-w.symm q).toNat = j := rfl
    rw [hj] at hwa
    rcases lt_or_ge j k with hjk | hjk
    · have hanti : lam.rowLen (k - 1) ≤ lam.rowLen j := lam.rowLen_anti j (k - 1) (by omega)
      omega
    · have hanti : lam.rowLen j ≤ lam.rowLen k := lam.rowLen_anti k j hjk
      omega

/-- For a Young diagram $\lambda$ and $k \ge 1$, the box $(0, \lambda_k - k)$ is a southeast
corner of the Rothe diagram of $w_\lambda$ if and only if $\lambda_{k+1} < \lambda_k$. -/
theorem isSoutheastCorner_ofYoungDiagram_iff (lam : YoungDiagram) {k : ℕ} (hk : 1 ≤ k) :
    IsSoutheastCorner (ofYoungDiagram lam).val 0 ((lam.rowLen (k - 1) : ℤ) - k) ↔
      lam.rowLen k < lam.rowLen (k - 1) := by
  let w := (ofYoungDiagram lam).val
  let q : ℤ := (lam.rowLen (k - 1) : ℤ) - k
  rw [isSoutheastCorner_iff_lt_and_le, ofYoungDiagram_symm_apply_sub_add_one lam hk,
    pos_ofYoungDiagram_symm_apply_iff lam hk]
  refine ⟨fun ⟨_, _, hlt, _⟩ ↦ hlt, fun hlt ↦ ⟨?_, ?_, hlt, by omega⟩⟩
  · have hw0 := ofYoungDiagram_apply_nonpos lam (le_refl (0 : ℤ))
    have h0 : (-(0 : ℤ)).toNat = 0 := rfl
    rw [h0, add_zero] at hw0
    have hanti : lam.rowLen (k - 1) ≤ lam.rowLen 0 := lam.rowLen_anti 0 (k - 1) (Nat.zero_le _)
    omega
  · have hpos : 0 < w.symm q := (pos_ofYoungDiagram_symm_apply_iff lam hk).mpr hlt
    have hmono := strictMono_ofYoungDiagram_pos lam
    have hle : w 1 ≤ w (w.symm q) :=
      hmono.monotone (show (⟨1, Int.one_pos⟩ : {x : ℤ // 0 < x}) ≤ ⟨w.symm q, hpos⟩ by
        change 1 ≤ w.symm q
        omega)
    simpa [w, q] using hle

/-- Complete characterization of the essential set of the Grassmannian permutation $w_\lambda$
associated to a Young diagram $\lambda$: $(k, p, q) \in \mathrm{Ess}(w_\lambda)$ if and only if
$k \ge 1$, $p = 0$, $q = \lambda_k - k$, and $\lambda_{k+1} < \lambda_k$. -/
theorem inEssentialSet_ofYoungDiagram_iff (lam : YoungDiagram) {k : ℕ} {p q : ℤ} :
    InEssentialSet (ofYoungDiagram lam).val k p q ↔
      1 ≤ k ∧ p = 0 ∧ q = (lam.rowLen (k - 1) : ℤ) - k ∧ lam.rowLen k < lam.rowLen (k - 1) := by
  let w := (ofYoungDiagram lam).val
  refine ⟨fun ⟨hcorner, hk⟩ ↦ ?_, fun ⟨hk1, hp, hq, hlt⟩ ↦ ?_⟩
  · have hp0 : p = 0 :=
      eq_zero_of_isGrassmannian_of_isSoutheastCorner (isGrassmannian_ofYoungDiagram lam) hcorner
    subst hp0
    have hcorner' := isSoutheastCorner_iff_lt_and_le.mp hcorner
    have ha0 : w.symm (q + 1) ≤ 0 := hcorner'.2.2.2
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (-w.symm (q + 1)).toNat = i := ⟨_, rfl⟩
    have hwa := ofYoungDiagram_apply_nonpos lam ha0
    rw [w.apply_symm_apply, hi] at hwa
    have hqm : q = (lam.rowLen (i + 1 - 1) : ℤ) - (i + 1 : ℕ) := by
      simp only [Nat.add_sub_cancel]
      omega
    subst hqm
    have hm_eq : k = i + 1 := by
      rw [hk, bruhatRank_ofYoungDiagram_zero lam (Nat.succ_pos i)]
    subst hm_eq
    exact ⟨Nat.succ_pos i, rfl, rfl,
      (isSoutheastCorner_ofYoungDiagram_iff lam (Nat.succ_pos i)).mp hcorner⟩
  · subst hp
    subst hq
    exact ⟨(isSoutheastCorner_ofYoungDiagram_iff lam hk1).mpr hlt,
      (bruhatRank_ofYoungDiagram_zero lam hk1).symm⟩

/-- A 1D Grassmannian rank function $d : \mathbb{Z} \to \mathbb{N}$ satisfying the base bound
$d(q) \ge (-q)_+$ and the 1-Lipschitz antitone step $d(q + 1) \le d(q) \le d(q + 1) + 1$. -/
@[expose] def IsGrassmannianRankFunction (d : ℤ → ℕ) : Prop :=
  (∀ q : ℤ, (-q).toNat ≤ d q) ∧
    (∀ q : ℤ, d (q + 1) ≤ d q) ∧
    (∀ q : ℤ, d q ≤ d (q + 1) + 1)

@[grind =]
lemma isGrassmannianRankFunction_iff {d : ℤ → ℕ} :
    IsGrassmannianRankFunction d ↔
      (∀ q : ℤ, (-q).toNat ≤ d q) ∧
        (∀ q : ℤ, d (q + 1) ≤ d q) ∧
        (∀ q : ℤ, d q ≤ d (q + 1) + 1) :=
  Iff.rfl

/-- Evaluating any 2D rank function $r$ at $p = 0$ yields a 1D Grassmannian rank function. -/
lemma IsRankFunction.isGrassmannianRankFunction_zero {r : ℤ → ℤ → ℕ} (hr : IsRankFunction r) :
    IsGrassmannianRankFunction (r 0) :=
  ⟨fun q ↦ by simpa using hr.1 0 q, fun q ↦ hr.2.2.2.1 0 q, fun q ↦ hr.2.2.2.2 0 q⟩

/-- Non-vacuity witness: there exists a function satisfying `IsGrassmannianRankFunction`. -/
lemma exists_isGrassmannianRankFunction : ∃ d : ℤ → ℕ, IsGrassmannianRankFunction d :=
  ⟨bruhatRank (simpleReflection 0).val 0,
    (isRankFunction_bruhatRank (simpleReflection 0).property).isGrassmannianRankFunction_zero⟩

/-- Non-tautology witness: the identically zero function does not satisfy
`IsGrassmannianRankFunction`. -/
lemma not_isGrassmannianRankFunction_zero : ¬ IsGrassmannianRankFunction (fun _ ↦ 0) := by
  rw [isGrassmannianRankFunction_iff]
  intro ⟨h, _⟩
  have h1 := h (-1)
  omega

private lemma rowLen_eq_zero_of_colLen_zero_le (lam : YoungDiagram) {i : ℕ}
    (hi : lam.colLen 0 ≤ i) : lam.rowLen i = 0 := by
  by_contra hne
  have hmem : (i, 0) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
  have hlt : i < lam.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp hmem
  omega

/-- For a Young diagram $\lambda$ with at most $s$ rows ($\lambda.\mathrm{colLen}(0) \le s$), the
Grassmannian conditions $d(\lambda_k - k) \ge k$ for all $k \ge 1$ hold if and only if they hold
for $1 \le k \le s$. -/
theorem forall_le_ofYoungDiagram_iff_le_bound (lam : YoungDiagram) {s : ℕ}
    (hs : lam.colLen 0 ≤ s) {d : ℤ → ℕ} (hd : IsGrassmannianRankFunction d) :
    (∀ k ≥ 1, k ≤ d ((lam.rowLen (k - 1) : ℤ) - k)) ↔
      ∀ k, 1 ≤ k → k ≤ s → k ≤ d ((lam.rowLen (k - 1) : ℤ) - k) := by
  refine ⟨fun h k hk1 _ ↦ h k hk1, fun h k hk1 ↦ ?_⟩
  by_cases hks : k ≤ s
  · exact h k hk1 hks
  · have hzero : lam.rowLen (k - 1) = 0 := rowLen_eq_zero_of_colLen_zero_le lam (by omega)
    have hbase := hd.1 (-(k : ℤ))
    rw [hzero]
    simpa using hbase

/-- For any Young diagram $\lambda$, the Grassmannian conditions $d(\lambda_k - k) \ge k$ for all
$k \ge 1$ hold if and only if they hold at the corners $k \ge 1$ where
$\lambda_{k+1} < \lambda_k$. -/
theorem forall_le_ofYoungDiagram_iff_corners (lam : YoungDiagram) {d : ℤ → ℕ}
    (hd : IsGrassmannianRankFunction d) :
    (∀ k ≥ 1, k ≤ d ((lam.rowLen (k - 1) : ℤ) - k)) ↔
      ∀ k ≥ 1, lam.rowLen k < lam.rowLen (k - 1) → k ≤ d ((lam.rowLen (k - 1) : ℤ) - k) := by
  refine ⟨fun h k hk1 _ ↦ h k hk1, fun hcorner k hk1 ↦ ?_⟩
  let N : ℕ := lam.colLen 0 + 1
  suffices h : ∀ (m : ℕ) (k' : ℕ), 1 ≤ k' → N - k' = m →
      k' ≤ d ((lam.rowLen (k' - 1) : ℤ) - k') from
    h (N - k) k hk1 rfl
  intro m
  induction m with
  | zero =>
    intro k' hk' hm
    by_cases hlt : lam.rowLen k' < lam.rowLen (k' - 1)
    · exact hcorner k' hk' hlt
    · have hzero : lam.rowLen (k' - 1) = 0 := rowLen_eq_zero_of_colLen_zero_le lam (by omega)
      have hbase := hd.1 (-(k' : ℤ))
      rw [hzero]
      simpa using hbase
  | succ m ih =>
    intro k' hk' hm
    by_cases hlt : lam.rowLen k' < lam.rowLen (k' - 1)
    · exact hcorner k' hk' hlt
    · have heq : lam.rowLen k' = lam.rowLen (k' - 1) :=
        le_antisymm (lam.rowLen_anti (k' - 1) k' (by omega)) (not_lt.mp hlt)
      have hih := ih (k' + 1) (by omega) (by omega)
      have hstep := hd.2.2 ((lam.rowLen (k' - 1) : ℤ) - k' - 1)
      have hq : (lam.rowLen (k' + 1 - 1) : ℤ) - (k' + 1 : ℕ) =
          (lam.rowLen (k' - 1) : ℤ) - k' - 1 := by
        simp only [Nat.add_sub_cancel, heq]
        push_cast
        omega
      rw [hq] at hih
      simp only [sub_add_cancel] at hstep
      omega

/-- For a Young diagram $\lambda$ and any 2D rank function $r$, the full 2D Schubert conditions
$r(p, q) \ge k_{w_\lambda}(p, q)$ for all $(p, q) \in \mathbb{Z} \times \mathbb{Z}$ are equivalent
to the 1D Grassmannian conditions $r(0, \lambda_k - k) \ge k$ for all $k \ge 1$. -/
theorem forall_bruhatRank_ofYoungDiagram_le_iff (lam : YoungDiagram) {r : ℤ → ℤ → ℕ}
    (hr : IsRankFunction r) :
    (∀ p q : ℤ, bruhatRank (ofYoungDiagram lam).val p q ≤ r p q) ↔
      ∀ k ≥ 1, k ≤ r 0 ((lam.rowLen (k - 1) : ℤ) - k) := by
  rw [forall_bruhatRank_le_iff_forall_inEssentialSet (ofYoungDiagram lam).property hr,
    forall_le_ofYoungDiagram_iff_corners lam hr.isGrassmannianRankFunction_zero]
  refine ⟨fun h k hk1 hlt ↦ h k 0 ((lam.rowLen (k - 1) : ℤ) - k)
    ((inEssentialSet_ofYoungDiagram_iff lam).mpr ⟨hk1, rfl, rfl, hlt⟩),
    fun h k p q hess ↦ ?_⟩
  obtain ⟨hk1, rfl, rfl, hlt⟩ := (inEssentialSet_ofYoungDiagram_iff lam).mp hess
  exact h k hk1 hlt

end GrassmannianEssentialSet

end PaperLib.Combinatorics.IntPerm

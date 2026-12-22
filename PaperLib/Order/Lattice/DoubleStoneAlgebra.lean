module

public import PaperLib.Order.Lattice.FilterIdeal
public import PaperLib.Order.Lattice.InvolutionLattice

/-!
# Double Stone Algebras, Morphisms, and Varlet's Regularity Characterization

This module formalizes **double Stone algebras**, their equational calculus (Stone and dual-Stone
De Morgan laws, triple-complement reductions, and center-complement identities), bundled
structure-preserving homomorphisms and isomorphisms (`DoubleStoneHomClass`, `DoubleStoneHom`,
`DoubleStoneEquiv`), **regular double Stone algebras** (**RDSAs**) defined by Moisil's
determination principle, and Varlet's equational characterization $a \wedge a^+ \le b \vee b^*$.

## Main declarations

- `DoubleStoneAlgebra`, `DoubleStoneAlgebra.pcompl`, `DoubleStoneAlgebra.dpcompl`,
  `DoubleStoneAlgebra.ext`: bounded distributive lattices equipped with a pseudocomplement $a^*$
  and dual pseudocomplement $a^+$ satisfying Stone's identity $a^* \vee a^{**} = 1$ and its dual
  $a^+ \wedge a^{++} = 0$.
- `DoubleStoneAlgebra.pcompl_inf`, `DoubleStoneAlgebra.dpcompl_sup`,
  `DoubleStoneAlgebra.dpcompl_dpcompl_eq_pcompl_dpcompl`,
  `DoubleStoneAlgebra.pcompl_pcompl_sup_dpcompl_eq_top`,
  `DoubleStoneAlgebra.dpcompl_dpcompl_inf_pcompl_eq_bot`: Stone and dual-Stone De Morgan laws and
  center-complement identities.
- `DoubleStoneHomClass`, `DoubleStoneHom`, `DoubleStoneEquiv`, `DoubleStoneEquiv.ofBijective`:
  bundled double Stone homomorphisms and isomorphisms.
- `RegularDoubleStoneAlgebra`, `RegularDoubleStoneAlgebra.inf_dpcompl_le_sup_pcompl`,
  `RegularDoubleStoneAlgebra.ofVarlet`: regular double Stone algebras and
  Varlet's equational characterization $a \wedge a^+ \le b \vee b^*$.

## References

* Ivo Düntsch, Ewa Orłowska, *Discrete dualities for some algebras from rough sets*,
  arXiv:2601.05843 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Double Stone algebras and equational calculus -/

/-- A **double Stone algebra** is a bounded distributive lattice $L$ equipped with a
pseudocomplement $a \mapsto a^*$ (`pcompl`) and a dual pseudocomplement $a \mapsto a^+$ (`dpcompl`)
satisfying Stone's identity $a^* \vee a^{**} = 1$ and its dual $a^+ \wedge a^{++} = 0$. -/
class DoubleStoneAlgebra (L : Type*) extends DistribLattice L, BoundedOrder L where
  /-- The pseudocomplement operation $a \mapsto a^*$. -/
  pcompl : L → L
  /-- The dual pseudocomplement operation $a \mapsto a^+$. -/
  dpcompl : L → L
  /-- Galois characterization of the pseudocomplement: $b \le a^* \iff b \wedge a = 0$. -/
  le_pcompl_iff (a b : L) : b ≤ pcompl a ↔ b ⊓ a = ⊥
  /-- Dual Galois characterization of the dual pseudocomplement:
  $a^+ \le b \iff b \vee a = 1$. -/
  dpcompl_le_iff (a b : L) : dpcompl a ≤ b ↔ b ⊔ a = ⊤
  /-- Stone's identity: $a^* \vee a^{**} = 1$. -/
  pcompl_sup_pcompl_pcompl (a : L) : pcompl a ⊔ pcompl (pcompl a) = ⊤
  /-- Dual Stone identity: $a^+ \wedge a^{++} = 0$. -/
  dpcompl_inf_dpcompl_dpcompl (a : L) : dpcompl a ⊓ dpcompl (dpcompl a) = ⊥

namespace DoubleStoneAlgebra

attribute [simp, grind =] pcompl_sup_pcompl_pcompl dpcompl_inf_dpcompl_dpcompl

/-- Two double Stone algebra structures over the same distributive lattice coincide, since
`BoundedOrder`, `pcompl`, and `dpcompl` are uniquely determined by the lattice order. -/
@[ext]
theorem ext {L : Type*} {inst₁ inst₂ : DoubleStoneAlgebra L}
    (hlat : inst₁.toDistribLattice = inst₂.toDistribLattice) : inst₁ = inst₂ := by
  cases inst₁ with
  | @mk d₁ b₁ p₁ dp₁ lp₁ dpl₁ =>
    cases inst₂ with
    | @mk d₂ b₂ p₂ dp₂ lp₂ dpl₂ =>
      dsimp only at hlat
      subst hlat
      have hb : b₁ = b₂ := Subsingleton.elim _ _
      subst hb
      congr
      · funext a
        exact le_antisymm ((lp₂ a (p₁ a)).mpr ((lp₁ a (p₁ a)).mp le_rfl))
          ((lp₁ a (p₂ a)).mpr ((lp₂ a (p₂ a)).mp le_rfl))
      · funext a
        exact le_antisymm ((dpl₁ a (dp₂ a)).mpr ((dpl₂ a (dp₂ a)).mp le_rfl))
          ((dpl₂ a (dp₁ a)).mpr ((dpl₁ a (dp₁ a)).mp le_rfl))

section Calculus

variable {L : Type*} [DoubleStoneAlgebra L]

/-- Basic meet annihilation: $a \wedge a^* = 0$. -/
@[simp, grind =]
theorem inf_pcompl_eq_bot (a : L) : a ⊓ pcompl a = ⊥ :=
  inf_comm a (pcompl a) ▸ (le_pcompl_iff a (pcompl a)).mp le_rfl

/-- Basic meet annihilation (left form): $a^* \wedge a = 0$. -/
@[simp, grind =]
theorem pcompl_inf_eq_bot (a : L) : pcompl a ⊓ a = ⊥ :=
  (le_pcompl_iff a (pcompl a)).mp le_rfl

/-- Basic join saturation: $a \vee a^+ = 1$. -/
@[simp, grind =]
theorem sup_dpcompl_eq_top (a : L) : a ⊔ dpcompl a = ⊤ :=
  sup_comm a (dpcompl a) ▸ (dpcompl_le_iff a (dpcompl a)).mp le_rfl

/-- Basic join saturation (left form): $a^+ \vee a = 1$. -/
@[simp, grind =]
theorem dpcompl_sup_eq_top (a : L) : dpcompl a ⊔ a = ⊤ :=
  (dpcompl_le_iff a (dpcompl a)).mp le_rfl

/-- Pseudocomplement of the bottom element: $0^* = 1$. -/
@[simp, grind =]
theorem pcompl_bot : pcompl (⊥ : L) = ⊤ :=
  eq_top_iff.mpr ((le_pcompl_iff ⊥ ⊤).mpr (inf_bot_eq ⊤))

/-- Pseudocomplement of the top element: $1^* = 0$. -/
@[simp, grind =]
theorem pcompl_top : pcompl (⊤ : L) = ⊥ :=
  eq_bot_iff.mpr (by simpa using pcompl_inf_eq_bot (⊤ : L))

/-- Dual pseudocomplement of the top element: $1^+ = 0$. -/
@[simp, grind =]
theorem dpcompl_top : dpcompl (⊤ : L) = ⊥ :=
  eq_bot_iff.mpr ((dpcompl_le_iff ⊤ ⊥).mpr (sup_top_eq ⊥))

/-- Dual pseudocomplement of the bottom element: $0^+ = 1$. -/
@[simp, grind =]
theorem dpcompl_bot : dpcompl (⊥ : L) = ⊤ :=
  eq_top_iff.mpr (by simpa using dpcompl_sup_eq_top (⊥ : L))

/-- The pseudocomplement operation $a \mapsto a^*$ is antitone. -/
theorem pcompl_antitone : Antitone (pcompl : L → L) := fun _ b hab ↦
  (le_pcompl_iff _ _).mpr <|
    le_bot_iff.mp ((inf_le_inf_left (pcompl b) hab).trans (pcompl_inf_eq_bot b).le)

/-- Congruence lemma for `DoubleStoneAlgebra.pcompl`. -/
@[gcongr]
lemma pcompl_le_pcompl {a b : L} (h : a ≤ b) : pcompl b ≤ pcompl a := pcompl_antitone h

/-- The dual pseudocomplement operation $a \mapsto a^+$ is antitone. -/
theorem dpcompl_antitone : Antitone (dpcompl : L → L) := fun a _ hab ↦
  (dpcompl_le_iff _ _).mpr <|
    top_le_iff.mp ((dpcompl_sup_eq_top a).ge.trans (sup_le_sup_left hab (dpcompl a)))

/-- Congruence lemma for `DoubleStoneAlgebra.dpcompl`. -/
@[gcongr]
lemma dpcompl_le_dpcompl {a b : L} (h : a ≤ b) : dpcompl b ≤ dpcompl a := dpcompl_antitone h

/-- Double pseudocomplement inflation: $a \le a^{**}$. -/
theorem le_pcompl_pcompl (a : L) : a ≤ pcompl (pcompl a) :=
  (le_pcompl_iff (pcompl a) a).mpr (inf_pcompl_eq_bot a)

/-- Double dual-pseudocomplement deflation: $a^{++} \le a$. -/
theorem dpcompl_dpcompl_le (a : L) : dpcompl (dpcompl a) ≤ a :=
  (dpcompl_le_iff (dpcompl a) a).mpr (sup_dpcompl_eq_top a)

/-- Triple pseudocomplement reduction: $a^{***} = a^*$. -/
@[simp, grind =]
theorem pcompl_pcompl_pcompl (a : L) : pcompl (pcompl (pcompl a)) = pcompl a :=
  le_antisymm (pcompl_antitone (le_pcompl_pcompl a)) (le_pcompl_pcompl (pcompl a))

/-- Triple dual-pseudocomplement reduction: $a^{+++} = a^+$. -/
@[simp, grind =]
theorem dpcompl_dpcompl_dpcompl (a : L) : dpcompl (dpcompl (dpcompl a)) = dpcompl a :=
  le_antisymm (dpcompl_dpcompl_le (dpcompl a)) (dpcompl_antitone (dpcompl_dpcompl_le a))

/-- Pseudocomplement distributes as a De Morgan law over joins: $(a \vee b)^* = a^* \wedge b^*$. -/
@[simp, grind =]
theorem pcompl_sup (a b : L) : pcompl (a ⊔ b) = pcompl a ⊓ pcompl b := by
  refine le_antisymm (le_inf (pcompl_antitone le_sup_left) (pcompl_antitone le_sup_right)) ?_
  rw [le_pcompl_iff, inf_sup_left]
  have ha : (pcompl a ⊓ pcompl b) ⊓ a = ⊥ := by
    calc (pcompl a ⊓ pcompl b) ⊓ a = (pcompl a ⊓ a) ⊓ pcompl b := by ac_rfl
      _ = ⊥ := by rw [pcompl_inf_eq_bot, bot_inf_eq]
  have hb : (pcompl a ⊓ pcompl b) ⊓ b = ⊥ := by
    calc (pcompl a ⊓ pcompl b) ⊓ b = pcompl a ⊓ (pcompl b ⊓ b) := inf_assoc _ _ _
      _ = ⊥ := by rw [pcompl_inf_eq_bot, inf_bot_eq]
  rw [ha, hb, sup_bot_eq]

/-- Dual pseudocomplement distributes as a De Morgan law over meets:
$(a \wedge b)^+ = a^+ \vee b^+$. -/
@[simp, grind =]
theorem dpcompl_inf (a b : L) : dpcompl (a ⊓ b) = dpcompl a ⊔ dpcompl b := by
  refine le_antisymm ?_ (sup_le (dpcompl_antitone inf_le_left) (dpcompl_antitone inf_le_right))
  rw [dpcompl_le_iff, sup_inf_left]
  have ha : (dpcompl a ⊔ dpcompl b) ⊔ a = ⊤ := by
    calc (dpcompl a ⊔ dpcompl b) ⊔ a = (dpcompl a ⊔ a) ⊔ dpcompl b := by ac_rfl
      _ = ⊤ := by rw [dpcompl_sup_eq_top, top_sup_eq]
  have hb : (dpcompl a ⊔ dpcompl b) ⊔ b = ⊤ := by
    calc (dpcompl a ⊔ dpcompl b) ⊔ b = dpcompl a ⊔ (dpcompl b ⊔ b) := sup_assoc _ _ _
      _ = ⊤ := by rw [dpcompl_sup_eq_top, sup_top_eq]
  rw [ha, hb, inf_top_eq]

/-- Stone's De Morgan law for pseudocomplements of meets: $(a \wedge b)^* = a^* \vee b^*$. -/
@[simp, grind =]
theorem pcompl_inf (a b : L) : pcompl (a ⊓ b) = pcompl a ⊔ pcompl b := by
  apply le_antisymm
  · set x := pcompl (a ⊓ b)
    have hxb : x ⊓ a ≤ pcompl b := by
      rw [le_pcompl_iff, inf_assoc]
      exact pcompl_inf_eq_bot (a ⊓ b)
    have hxa : x ⊓ pcompl (pcompl b) ≤ pcompl a := by
      rw [le_pcompl_iff]
      have hle : (x ⊓ pcompl (pcompl b)) ⊓ a ≤ pcompl b ⊓ pcompl (pcompl b) := by
        calc
          (x ⊓ pcompl (pcompl b)) ⊓ a = (x ⊓ a) ⊓ pcompl (pcompl b) := by ac_rfl
          _ ≤ pcompl b ⊓ pcompl (pcompl b) := inf_le_inf_right _ hxb
      rw [inf_pcompl_eq_bot] at hle
      exact le_bot_iff.mp hle
    calc
      x = x ⊓ ⊤ := (inf_top_eq x).symm
      _ = x ⊓ (pcompl b ⊔ pcompl (pcompl b)) := by rw [pcompl_sup_pcompl_pcompl]
      _ = (x ⊓ pcompl b) ⊔ (x ⊓ pcompl (pcompl b)) := inf_sup_left _ _ _
      _ ≤ pcompl b ⊔ pcompl a := sup_le_sup inf_le_right hxa
      _ = pcompl a ⊔ pcompl b := sup_comm _ _
  · exact sup_le (pcompl_antitone inf_le_left) (pcompl_antitone inf_le_right)

/-- Dual Stone De Morgan law for dual pseudocomplements of joins:
$(a \vee b)^+ = a^+ \wedge b^+$. -/
@[simp, grind =]
theorem dpcompl_sup (a b : L) : dpcompl (a ⊔ b) = dpcompl a ⊓ dpcompl b := by
  apply le_antisymm
  · exact le_inf (dpcompl_antitone le_sup_left) (dpcompl_antitone le_sup_right)
  · set x := dpcompl (a ⊔ b)
    have hxb : dpcompl b ≤ x ⊔ a := by
      rw [dpcompl_le_iff]
      calc
        (x ⊔ a) ⊔ b = x ⊔ (a ⊔ b) := sup_assoc _ _ _
        _ = (a ⊔ b) ⊔ x := sup_comm _ _
        _ = ⊤ := sup_dpcompl_eq_top (a ⊔ b)
    have hxa : dpcompl a ≤ x ⊔ dpcompl (dpcompl b) := by
      rw [dpcompl_le_iff]
      have hge : dpcompl b ⊓ dpcompl (dpcompl b) ≤ (x ⊔ dpcompl (dpcompl b)) ⊔ a := by
        calc
          dpcompl b ⊓ dpcompl (dpcompl b) ≤ (x ⊔ a) ⊓ dpcompl (dpcompl b) :=
            inf_le_inf_right _ hxb
          _ ≤ (x ⊔ a) ⊔ dpcompl (dpcompl b) := inf_le_sup
          _ = (x ⊔ dpcompl (dpcompl b)) ⊔ a := by ac_rfl
      rw [dpcompl_inf_dpcompl_dpcompl] at hge
      have htop : ⊤ ≤ (x ⊔ dpcompl (dpcompl b)) ⊔ a := by
        calc
          ⊤ = dpcompl b ⊔ dpcompl (dpcompl b) := (sup_dpcompl_eq_top (dpcompl b)).symm
          _ ≤ (x ⊔ a) ⊔ dpcompl (dpcompl b) := sup_le_sup_right hxb _
          _ = (x ⊔ dpcompl (dpcompl b)) ⊔ a := by ac_rfl
      exact top_le_iff.mp htop
    calc
      dpcompl a ⊓ dpcompl b ≤ (x ⊔ dpcompl (dpcompl b)) ⊓ (x ⊔ dpcompl b) :=
        inf_le_inf hxa le_sup_right
      _ = x ⊔ (dpcompl (dpcompl b) ⊓ dpcompl b) := (sup_inf_left _ _ _).symm
      _ = x ⊔ ⊥ := by rw [inf_comm, dpcompl_inf_dpcompl_dpcompl]
      _ = x := sup_bot_eq x

/-- Center coincidence identity: $a^{++} = (a^+)^*$. -/
@[grind =]
theorem dpcompl_dpcompl_eq_pcompl_dpcompl (a : L) : dpcompl (dpcompl a) = pcompl (dpcompl a) := by
  apply le_antisymm
  · rw [le_pcompl_iff, inf_comm]
    exact dpcompl_inf_dpcompl_dpcompl a
  · set x := pcompl (dpcompl a)
    calc
      x = x ⊓ ⊤ := (inf_top_eq x).symm
      _ = x ⊓ (dpcompl a ⊔ dpcompl (dpcompl a)) := by rw [sup_dpcompl_eq_top]
      _ = (x ⊓ dpcompl a) ⊔ (x ⊓ dpcompl (dpcompl a)) := inf_sup_left _ _ _
      _ = ⊥ ⊔ (x ⊓ dpcompl (dpcompl a)) := by rw [pcompl_inf_eq_bot]
      _ ≤ dpcompl (dpcompl a) := by rw [bot_sup_eq]; exact inf_le_right

/-- Center-complement join saturation: $a^{**} \vee a^+ = 1$. -/
@[simp, grind =]
theorem pcompl_pcompl_sup_dpcompl_eq_top (a : L) : pcompl (pcompl a) ⊔ dpcompl a = ⊤ := by
  have hbot : dpcompl (dpcompl a) ⊓ pcompl a = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_right (pcompl a) (dpcompl_dpcompl_le a)).trans
      (inf_pcompl_eq_bot a).le)
  have htop := congrArg pcompl hbot
  rw [pcompl_inf, pcompl_bot, ← dpcompl_dpcompl_eq_pcompl_dpcompl (dpcompl a),
    dpcompl_dpcompl_dpcompl] at htop
  rw [sup_comm]
  exact htop

/-- Center-complement meet annihilation: $a^{++} \wedge a^* = 0$. -/
@[simp, grind =]
theorem dpcompl_dpcompl_inf_pcompl_eq_bot (a : L) : dpcompl (dpcompl a) ⊓ pcompl a = ⊥ :=
  le_bot_iff.mp
    ((inf_le_inf_right (pcompl a) (dpcompl_dpcompl_le a)).trans
      (inf_pcompl_eq_bot a).le)

/-- Iterated pseudocomplement $a \mapsto a^{**}$ is monotone. -/
lemma pcompl_pcompl_mono : Monotone (fun a : L ↦ pcompl (pcompl a)) :=
  fun _ _ hab ↦ pcompl_antitone (pcompl_antitone hab)

/-- Iterated dual pseudocomplement $a \mapsto a^{++}$ is monotone. -/
lemma dpcompl_dpcompl_mono : Monotone (fun a : L ↦ dpcompl (dpcompl a)) :=
  fun _ _ hab ↦ dpcompl_antitone (dpcompl_antitone hab)

/-- Iterated pseudocomplement $a \mapsto a^{**}$ preserves meets. -/
@[grind =]
lemma pcompl_pcompl_inf (a b : L) :
    pcompl (pcompl (a ⊓ b)) = pcompl (pcompl a) ⊓ pcompl (pcompl b) := by
  rw [pcompl_inf, pcompl_sup]

/-- Iterated pseudocomplement $a \mapsto a^{**}$ preserves joins. -/
@[grind =]
lemma pcompl_pcompl_sup (a b : L) :
    pcompl (pcompl (a ⊔ b)) = pcompl (pcompl a) ⊔ pcompl (pcompl b) := by
  rw [pcompl_sup, pcompl_inf]

/-- Iterated dual pseudocomplement $a \mapsto a^{++}$ preserves meets. -/
@[grind =]
lemma dpcompl_dpcompl_inf (a b : L) :
    dpcompl (dpcompl (a ⊓ b)) = dpcompl (dpcompl a) ⊓ dpcompl (dpcompl b) := by
  rw [dpcompl_inf, dpcompl_sup]

/-- Iterated dual pseudocomplement $a \mapsto a^{++}$ preserves joins. -/
@[grind =]
lemma dpcompl_dpcompl_sup (a b : L) :
    dpcompl (dpcompl (a ⊔ b)) = dpcompl (dpcompl a) ⊔ dpcompl (dpcompl b) := by
  rw [dpcompl_sup, dpcompl_inf]

end Calculus

end DoubleStoneAlgebra

/-! ### Bundled double Stone homomorphisms and isomorphisms -/

section Morphisms

/-- `DoubleStoneHomClass F L M` asserts that `F` is a type of bounded lattice homomorphisms
preserving `DoubleStoneAlgebra.pcompl` and `DoubleStoneAlgebra.dpcompl`. -/
class DoubleStoneHomClass (F L M : Type*) [DoubleStoneAlgebra L] [DoubleStoneAlgebra M]
    [FunLike F L M] : Prop extends BoundedLatticeHomClass F L M where
  /-- A double Stone homomorphism commutes with `DoubleStoneAlgebra.pcompl`. -/
  map_pcompl (f : F) (a : L) :
    f (DoubleStoneAlgebra.pcompl a) = DoubleStoneAlgebra.pcompl (f a)
  /-- A double Stone homomorphism commutes with `DoubleStoneAlgebra.dpcompl`. -/
  map_dpcompl (f : F) (a : L) :
    f (DoubleStoneAlgebra.dpcompl a) = DoubleStoneAlgebra.dpcompl (f a)

export DoubleStoneHomClass (map_pcompl map_dpcompl)

attribute [simp, grind =] map_pcompl map_dpcompl

/-- Bundled double Stone algebra homomorphisms from `L` to `M`. -/
structure DoubleStoneHom (L M : Type*) [DoubleStoneAlgebra L] [DoubleStoneAlgebra M]
    extends BoundedLatticeHom L M where
  /-- Preservation of `DoubleStoneAlgebra.pcompl`. -/
  map_pcompl' : ∀ a : L, toFun (DoubleStoneAlgebra.pcompl a) = DoubleStoneAlgebra.pcompl (toFun a)
  /-- Preservation of `DoubleStoneAlgebra.dpcompl`. -/
  map_dpcompl' : ∀ a : L,
    toFun (DoubleStoneAlgebra.dpcompl a) = DoubleStoneAlgebra.dpcompl (toFun a)

namespace DoubleStoneHom

variable {L M N K : Type*} [DoubleStoneAlgebra L] [DoubleStoneAlgebra M]
  [DoubleStoneAlgebra N] [DoubleStoneAlgebra K]

/-- `DFunLike` instance for bundled double Stone homomorphisms. -/
instance instFunLike : FunLike (DoubleStoneHom L M) L M where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _, _⟩ := f
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _, _⟩ := g
    congr

/-- `DoubleStoneHomClass` instance for bundled double Stone homomorphisms. -/
instance instDoubleStoneHomClass : DoubleStoneHomClass (DoubleStoneHom L M) L M where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'
  map_pcompl f := f.map_pcompl'
  map_dpcompl f := f.map_dpcompl'

/-- Underlying function `f.toFun` equals its coercion `⇑f`. -/
@[simp, grind =] lemma toFun_eq_coe (f : DoubleStoneHom L M) : f.toFun = f := rfl

/-- Coercing the underlying bounded lattice homomorphism agrees with `⇑f`. -/
@[simp, grind =]
lemma coe_toBoundedLatticeHom (f : DoubleStoneHom L M) : ⇑f.toBoundedLatticeHom = f := rfl

/-- Coercion of `DoubleStoneHom.mk f hp hdp` equals `⇑f`. -/
@[simp, grind =]
lemma coe_mk (f : BoundedLatticeHom L M) (hp) (hdp) : ⇑(DoubleStoneHom.mk f hp hdp) = f := rfl

/-- Two double Stone homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : DoubleStoneHom L M} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

variable (L) in
/-- The identity double Stone homomorphism on `L`. -/
protected def id : DoubleStoneHom L L where
  toBoundedLatticeHom := BoundedLatticeHom.id L
  map_pcompl' _ := rfl
  map_dpcompl' _ := rfl

/-- Default `Inhabited` instance on endomorphisms `DoubleStoneHom L L`. -/
instance instInhabited : Inhabited (DoubleStoneHom L L) := ⟨DoubleStoneHom.id L⟩

/-- Coercion of `DoubleStoneHom.id L` is the identity function. -/
@[simp, grind =] lemma coe_id : ⇑(DoubleStoneHom.id L) = _root_.id := rfl

/-- Evaluation of `DoubleStoneHom.id L` returns its argument unchanged. -/
@[simp, grind =] lemma id_apply (a : L) : DoubleStoneHom.id L a = a := rfl

/-- Composition of double Stone homomorphisms. -/
def comp (g : DoubleStoneHom M N) (f : DoubleStoneHom L M) : DoubleStoneHom L N where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_pcompl' a := by simp
  map_dpcompl' a := by simp

/-- Coercion of composed double Stone homomorphisms is function composition. -/
@[simp, grind =]
lemma coe_comp (g : DoubleStoneHom M N) (f : DoubleStoneHom L M) : ⇑(g.comp f) = g ∘ f := rfl

/-- Pointwise evaluation of composed double Stone homomorphisms. -/
@[simp, grind =]
lemma comp_apply (g : DoubleStoneHom M N) (f : DoubleStoneHom L M) (a : L) :
    g.comp f a = g (f a) := rfl

/-- Composition of double Stone homomorphisms is associative. -/
@[simp, grind =]
lemma comp_assoc (h : DoubleStoneHom N K) (g : DoubleStoneHom M N) (f : DoubleStoneHom L M) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Composing a double Stone homomorphism on the right with `DoubleStoneHom.id` is the identity. -/
@[simp, grind =] lemma comp_id (f : DoubleStoneHom L M) : f.comp (DoubleStoneHom.id L) = f := rfl

/-- Composing a double Stone homomorphism on the left with `DoubleStoneHom.id` is the identity. -/
@[simp, grind =] lemma id_comp (f : DoubleStoneHom L M) : (DoubleStoneHom.id M).comp f = f := rfl

end DoubleStoneHom

/-- Bundled double Stone algebra isomorphisms from `L` to `M`. -/
structure DoubleStoneEquiv (L M : Type*) [DoubleStoneAlgebra L] [DoubleStoneAlgebra M]
    extends L ≃o M where
  /-- Preservation of `DoubleStoneAlgebra.pcompl`. -/
  map_pcompl' : ∀ a : L, toFun (DoubleStoneAlgebra.pcompl a) = DoubleStoneAlgebra.pcompl (toFun a)
  /-- Preservation of `DoubleStoneAlgebra.dpcompl`. -/
  map_dpcompl' : ∀ a : L,
    toFun (DoubleStoneAlgebra.dpcompl a) = DoubleStoneAlgebra.dpcompl (toFun a)

namespace DoubleStoneEquiv

variable {L M N : Type*} [DoubleStoneAlgebra L] [DoubleStoneAlgebra M] [DoubleStoneAlgebra N]

/-- Forgetting `map_pcompl'` and `map_dpcompl'` from `DoubleStoneEquiv L M` to `L ≃o M` is
injective. -/
lemma toRelIso_injective : Function.Injective (toRelIso : DoubleStoneEquiv L M → (L ≃o M))
  | ⟨e₁, _, _⟩, ⟨e₂, _, _⟩, h => by congr

/-- `DFunLike` instance for double Stone isomorphisms. -/
instance instFunLike : FunLike (DoubleStoneEquiv L M) L M where
  coe e := e.toFun
  coe_injective := DFunLike.coe_injective.comp toRelIso_injective

/-- `EquivLike` instance for double Stone isomorphisms. -/
instance instEquivLike : EquivLike (DoubleStoneEquiv L M) L M where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := DFunLike.ext' h

/-- `OrderIsoClass` instance for double Stone isomorphisms. -/
instance instOrderIsoClass : OrderIsoClass (DoubleStoneEquiv L M) L M where
  map_le_map_iff e := e.map_rel_iff'

/-- `DoubleStoneHomClass` instance for double Stone isomorphisms. -/
instance instDoubleStoneHomClass : DoubleStoneHomClass (DoubleStoneEquiv L M) L M where
  map_sup := map_sup
  map_inf := map_inf
  map_top := map_top
  map_bot := map_bot
  map_pcompl e := e.map_pcompl'
  map_dpcompl e := e.map_dpcompl'

/-- Coercing the underlying order isomorphism agrees with `⇑e`. -/
@[simp, grind =] lemma coe_toRelIso (e : DoubleStoneEquiv L M) : ⇑e.toRelIso = e := rfl

/-- Coercion of `DoubleStoneEquiv.mk e hp hdp` equals `⇑e`. -/
@[simp, grind =]
lemma coe_mk (e : L ≃o M) (hp) (hdp) : ⇑(DoubleStoneEquiv.mk e hp hdp) = e := rfl

/-- Two double Stone isomorphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : DoubleStoneEquiv L M} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Reinterpret a double Stone isomorphism as a bundled `DoubleStoneHom`. -/
def toDoubleStoneHom (e : DoubleStoneEquiv L M) : DoubleStoneHom L M where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  map_pcompl' := map_pcompl e
  map_dpcompl' := map_dpcompl e

/-- Coercion of `e.toDoubleStoneHom` agrees with `⇑e`. -/
@[simp, grind =]
lemma coe_toDoubleStoneHom (e : DoubleStoneEquiv L M) : ⇑e.toDoubleStoneHom = e := rfl

/-- Pointwise evaluation of `e.toDoubleStoneHom` agrees with `e`. -/
@[simp, grind =]
lemma toDoubleStoneHom_apply (e : DoubleStoneEquiv L M) (a : L) : e.toDoubleStoneHom a = e a := rfl

variable (L) in
/-- The identity double Stone isomorphism on `L`. -/
protected def refl : DoubleStoneEquiv L L where
  toRelIso := OrderIso.refl L
  map_pcompl' _ := rfl
  map_dpcompl' _ := rfl

/-- Coercion of `DoubleStoneEquiv.refl L` is the identity function. -/
@[simp, grind =] lemma coe_refl : ⇑(DoubleStoneEquiv.refl L) = _root_.id := rfl

/-- Evaluation of `DoubleStoneEquiv.refl L` returns its argument unchanged. -/
@[simp, grind =] lemma refl_apply (a : L) : DoubleStoneEquiv.refl L a = a := rfl

/-- Inverse of a double Stone isomorphism. -/
protected def symm (e : DoubleStoneEquiv L M) : DoubleStoneEquiv M L where
  toRelIso := e.toRelIso.symm
  map_pcompl' b := e.toRelIso.injective <| by
    change e.toFun (e.invFun (DoubleStoneAlgebra.pcompl b)) =
      e.toFun (DoubleStoneAlgebra.pcompl (e.invFun b))
    rw [e.map_pcompl', e.right_inv, e.right_inv]
  map_dpcompl' b := e.toRelIso.injective <| by
    change e.toFun (e.invFun (DoubleStoneAlgebra.dpcompl b)) =
      e.toFun (DoubleStoneAlgebra.dpcompl (e.invFun b))
    rw [e.map_dpcompl', e.right_inv, e.right_inv]

/-- Coercion of `e.toRelIso.symm` equals `⇑e.symm`. -/
@[simp, grind =]
lemma coe_toRelIso_symm (e : DoubleStoneEquiv L M) : ⇑e.toRelIso.symm = e.symm := rfl

/-- Left inverse law `e.symm (e a) = a`. -/
@[simp, grind =]
lemma symm_apply_apply (e : DoubleStoneEquiv L M) (a : L) : e.symm (e a) = a :=
  e.toRelIso.symm_apply_apply a

/-- Right inverse law `e (e.symm b) = b`. -/
@[simp, grind =]
lemma apply_symm_apply (e : DoubleStoneEquiv L M) (b : M) : e (e.symm b) = b :=
  e.toRelIso.apply_symm_apply b

/-- Involution law `e.symm.symm = e`. -/
@[simp, grind =] lemma symm_symm (e : DoubleStoneEquiv L M) : e.symm.symm = e := rfl

/-- The inverse of `DoubleStoneEquiv.refl L` is itself. -/
@[simp, grind =] lemma symm_refl : (DoubleStoneEquiv.refl L).symm = DoubleStoneEquiv.refl L := rfl

/-- Composition of double Stone isomorphisms. -/
protected def trans (e₁ : DoubleStoneEquiv L M) (e₂ : DoubleStoneEquiv M N) :
    DoubleStoneEquiv L N where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_pcompl' a := by
    change e₂ (e₁ (DoubleStoneAlgebra.pcompl a)) = DoubleStoneAlgebra.pcompl (e₂ (e₁ a))
    rw [map_pcompl, map_pcompl]
  map_dpcompl' a := by
    change e₂ (e₁ (DoubleStoneAlgebra.dpcompl a)) = DoubleStoneAlgebra.dpcompl (e₂ (e₁ a))
    rw [map_dpcompl, map_dpcompl]

/-- Coercion of composed double Stone isomorphisms is function composition. -/
@[simp, grind =]
lemma coe_trans (e₁ : DoubleStoneEquiv L M) (e₂ : DoubleStoneEquiv M N) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

/-- Pointwise evaluation of composed double Stone isomorphisms. -/
@[simp, grind =]
lemma trans_apply (e₁ : DoubleStoneEquiv L M) (e₂ : DoubleStoneEquiv M N) (a : L) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl

/-- Left identity law for double Stone isomorphism composition. -/
@[simp, grind =]
lemma refl_trans (e : DoubleStoneEquiv L M) : (DoubleStoneEquiv.refl L).trans e = e := rfl

/-- Right identity law for double Stone isomorphism composition. -/
@[simp, grind =]
lemma trans_refl (e : DoubleStoneEquiv L M) : e.trans (DoubleStoneEquiv.refl M) = e := rfl

/-- Pointwise evaluation of the inverse of a composed double Stone isomorphism. -/
@[simp, grind =]
lemma symm_trans_apply (e₁ : DoubleStoneEquiv L M) (e₂ : DoubleStoneEquiv M N) (c : N) :
    (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl

/-- Any bijective double Stone homomorphism upgrades to a double Stone isomorphism. -/
noncomputable def ofBijective (f : DoubleStoneHom L M) (hf : Function.Bijective f) :
    DoubleStoneEquiv L M where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {a b} := by
    change f a ≤ f b ↔ a ≤ b
    rw [← inf_eq_left, ← inf_eq_left (a := a), ← map_inf, hf.injective.eq_iff]
  map_pcompl' := map_pcompl f
  map_dpcompl' := map_dpcompl f

/-- Coercion of `DoubleStoneEquiv.ofBijective f hf` equals `⇑f`. -/
@[simp, grind =]
lemma coe_ofBijective (f : DoubleStoneHom L M) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl

/-- Pointwise evaluation of `DoubleStoneEquiv.ofBijective f hf` equals `f`. -/
lemma ofBijective_apply (f : DoubleStoneHom L M) (hf : Function.Bijective f) (a : L) :
    ofBijective f hf a = f a := rfl

end DoubleStoneEquiv

end Morphisms

/-! ### Regular double Stone algebras and Varlet's equational characterization -/

/-- A **regular double Stone algebra** (**RDSA**) is a double Stone algebra $L$ satisfying
Moisil's determination principle: $a^* = b^*$ and $a^+ = b^+$ imply $a = b$. -/
class RegularDoubleStoneAlgebra (L : Type*) extends DoubleStoneAlgebra L where
  /-- Moisil's determination axiom: $a^* = b^* \land a^+ = b^+ \implies a = b$. -/
  pcompl_eq_and_dpcompl_eq_imp_eq :
    ∀ {a b : L}, pcompl a = pcompl b → dpcompl a = dpcompl b → a = b

namespace RegularDoubleStoneAlgebra

open DoubleStoneAlgebra

/-- Varlet's equational identity: in every regular double Stone algebra,
$a \wedge a^+ \le b \vee b^*$ for all $a, b \in L$. -/
theorem inf_dpcompl_le_sup_pcompl {L : Type*} [RegularDoubleStoneAlgebra L] (a b : L) :
    a ⊓ dpcompl a ≤ b ⊔ pcompl b := by
  set x := (a ⊓ dpcompl a) ⊔ (b ⊔ pcompl b)
  set y := b ⊔ pcompl b
  have hy_p : pcompl y = ⊥ := by
    rw [pcompl_sup, inf_pcompl_eq_bot]
  have hx_p : pcompl x = ⊥ := by
    rw [pcompl_sup, hy_p, inf_bot_eq]
  have hx_dp : dpcompl x = dpcompl y := by
    rw [dpcompl_sup, dpcompl_inf, sup_dpcompl_eq_top, top_inf_eq]
  exact sup_eq_right.mp (pcompl_eq_and_dpcompl_eq_imp_eq (hx_p.trans hy_p.symm) hx_dp)

/-- Converse of Varlet's equational identity: any double Stone algebra satisfying
$a \wedge a^+ \le b \vee b^*$ for all $a, b \in L$ is regular. -/
@[instance_reducible]
def ofVarlet {L : Type*} [DoubleStoneAlgebra L]
    (h : ∀ a b : L, a ⊓ dpcompl a ≤ b ⊔ pcompl b) : RegularDoubleStoneAlgebra L where
  pcompl_eq_and_dpcompl_eq_imp_eq {a b} hp hdp := by
    have hle : ∀ u v : L, pcompl u = pcompl v → dpcompl u = dpcompl v → u ≤ v := by
      intro u v hpu hdpu
      have hu1 : u ≤ v ⊔ pcompl v := by
        calc
          u = u ⊓ ⊤ := (inf_top_eq u).symm
          _ = u ⊓ (v ⊔ dpcompl v) := by rw [sup_dpcompl_eq_top]
          _ = (u ⊓ v) ⊔ (u ⊓ dpcompl v) := inf_sup_left _ _ _
          _ = (u ⊓ v) ⊔ (u ⊓ dpcompl u) := by rw [← hdpu]
          _ ≤ v ⊔ (v ⊔ pcompl v) := sup_le_sup inf_le_right (h u v)
          _ = (v ⊔ v) ⊔ pcompl v := (sup_assoc _ _ _).symm
          _ = v ⊔ pcompl v := by rw [sup_idem]
      have hv_idem : v ⊓ pcompl (pcompl v) = v := (left_eq_inf.mpr (le_pcompl_pcompl v)).symm
      calc
        u = u ⊓ pcompl (pcompl u) := left_eq_inf.mpr (le_pcompl_pcompl u)
        _ = u ⊓ pcompl (pcompl v) := by rw [hpu]
        _ ≤ (v ⊔ pcompl v) ⊓ pcompl (pcompl v) := inf_le_inf_right _ hu1
        _ = (v ⊓ pcompl (pcompl v)) ⊔ (pcompl v ⊓ pcompl (pcompl v)) := inf_sup_right _ _ _
        _ = v ⊔ ⊥ := congrArg₂ (· ⊔ ·) hv_idem (inf_pcompl_eq_bot (pcompl v))
        _ = v := sup_bot_eq v
    exact le_antisymm (hle a b hp hdp) (hle b a hp.symm hdp.symm)

end RegularDoubleStoneAlgebra

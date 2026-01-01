

variable (α:Type) (t:α) (P:α → Prop)

-- okay now this one
def Bleh : (∃x, x=t ∧ P x) ↔ P t := 
  Iff.intro (
    fun (he: ∃x, x=t ∧ P x) =>
      -- this is essentially he, but ignoring the quantifier, x=t ∧ P x → P t
      let myimp (x:α) (h:x = t ∧ P x) : P t := Eq.subst (And.left h) (And.right h)
      -- this fails because my function 
      Exists.elim he myimp
  )
  (
    fun (hpt:P t) => 
    let ht : (t=t ∧ P t) := And.intro (Eq.refl t) (hpt)
    Exists.intro t ht 
  )
  

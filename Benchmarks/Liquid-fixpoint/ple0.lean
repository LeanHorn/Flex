import Flex

def adder (x y : Int) : Int := x + y

def adderProp : Prop :=
  ∀ x : Int, x = 5 → ∀ y : Int, y = 6 → adder x y = 11

theorem adderProof : adderProp := by
  flex  -- unfolds adder, omega closes

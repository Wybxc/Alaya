import Alaya.Tools.Wire
import Alaya.Examples.Inputs
import Alaya.Examples.Modules

namespace AlayaTest.Wire
open Alaya Alaya.Wire Alaya.Inputs

def roundTrip (n : Nat) (t : Raw) : Bool :=
  (decode (encode n t)).toOption == some (n,t)

#guard [even, addZero, nested, sample, badSample, swapped].all (roundTrip 0)
#guard roundTrip 1 (assoc (.param 0))
#guard (decode "[\"alaya/2\",0,[\"var\",1]]").toOption.isNone
#guard (decode "[\"alaya/1\",0,[\"var\",-1]]").toOption.isNone
#guard (decode "[\"alaya/1\",0,[\"var\",1,2]]").toOption.isNone
#guard (decode "[\"alaya/1\",0,[\"trust\",\"True\"]]").toOption.isNone
#guard encode 0 (Modules.source.promote Modules.intoLeft).erase ==
       encode 0 (Modules.source.promote Modules.intoRight).erase
#guard encode 0 Modules.source.erase == encode 0 addZero

end AlayaTest.Wire

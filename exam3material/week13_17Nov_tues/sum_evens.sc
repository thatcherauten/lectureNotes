// #Sireum #Logika
//@Logika: --manual

import org.sireum._
import org.sireum.justification._
import org.sireum.justification.natded.prop._

//sum of first n even numbers
def sumEvens(n: Z): Z = {
  //What can we use as the function contract?
  Contract(
    Requires(n >= 0), //precondition
    Ensures(Res[Z] == n*(n+1))
  )

  var sum: Z = 0
  var cur: Z = 0

  while (cur != n) {
    //what about our loop invariant?

    cur = cur + 1
    sum = sum + 2*cur
  }

  return sum
}

//////////// test code /////////

val num: Z = 5

//prove its precondition
Deduce(
  1 ( num == 5 ) by Premise,
  2 ( num >= 0 ) by Algebra*(1) //proves precondition
)

Deduce(
  1 ( num == 5 ) by Premise,
  2 ( num >= 0 ) by Algebra*(1)
)
var sum5evens: Z = sumEvens(num)

Deduce(
  1 ( sum5evens == num*(num+1) ) by Premise, //postcondition is true
  2 ( num == 5 ) by Premise,
  3 ( sum5evens == 30 ) by Algebra*(1,2)
)

Deduce(
  1 ( sum5evens == num*(num+1) ) by Premise,
  2 ( num == 5 ) by Premise,
  3 ( sum5evens == 30 ) by Algebra*(1, 2)
)
//sum of first 5 evens: ?
assert(sum5evens == 30)
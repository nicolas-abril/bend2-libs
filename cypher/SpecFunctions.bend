# The meaning of Cypher's functions on values: f(args) for the argument values
# args, in a graph. Sources: openCypher 9, "Functions"; the TCK (named at each
# function); Neo4j's manual where they say nothing.
#
# known(f) lists the functions defined here. What the others do is still the
# evaluator's own definition (ExprEval.apply_function), and Formal.bend takes
# it as their meaning: see the list in Formal.bend, "Functions".
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Outcome.bend as O

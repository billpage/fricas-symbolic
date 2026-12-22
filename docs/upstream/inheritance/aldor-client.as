-- Uses aldor-lib.ao.  Compiles with -DSAME, must not with -DOTHER:
--    aldor -DSAME -laldor aldor-client.as
#include "aldor"
#library Lib "aldor-lib.ao"
import from Lib;

#if SAME
f(x: Box Same): Box Base == x;
#endif
#if OTHER
f(x: Box Other): Box Base == x;
#endif

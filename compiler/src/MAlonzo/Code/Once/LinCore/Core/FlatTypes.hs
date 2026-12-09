{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.LinCore.Core.FlatTypes where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text

-- Once.LinCore.Core.FlatTypes.FTy
d_FTy_10 a0 = ()
data T_FTy_10
  = C_funit_14 | C_fvoid_16 | C_fw_18 AgdaAny |
    C__f'42'__20 T_FTy_10 T_FTy_10 | C__f'43'__22 T_FTy_10 T_FTy_10
-- Once.LinCore.Core.FlatTypes.⟦_⟧F
d_'10214'_'10215'F_26 :: () -> (AgdaAny -> ()) -> T_FTy_10 -> ()
d_'10214'_'10215'F_26 = erased
-- Once.LinCore.Core.FlatTypes.Base
d_Base_48 = ()
data T_Base_48 = C_int_50 | C_float_52
-- Once.LinCore.Core.FlatTypes.⟦_⟧b
d_'10214'_'10215'b_54 :: T_Base_48 -> ()
d_'10214'_'10215'b_54 = erased
-- Once.LinCore.Core.FlatTypes.Lit
d_Lit_56 :: T_Base_48 -> ()
d_Lit_56 = erased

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

module MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text

-- Once.LinCore.CoreOpt.Recognise.Entry.Entry
d_Entry_10 = ()
data T_Entry_10 = C_plus_12
-- Once.LinCore.CoreOpt.Recognise.Entry.unitLit
d_unitLit_14 :: T_Entry_10 -> Integer
d_unitLit_14 ~v0 = du_unitLit_14
du_unitLit_14 :: Integer
du_unitLit_14 = coe (0 :: Integer)
-- Once.LinCore.CoreOpt.Recognise.Entry.Gen
d_Gen_16 = ()
data T_Gen_16 = C_g'45'head_18 | C_g'45'lit_20 Integer

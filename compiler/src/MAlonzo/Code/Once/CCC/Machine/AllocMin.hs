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

module MAlonzo.Code.Once.CCC.Machine.AllocMin where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore

-- Once.CCC.Machine.AllocMin.AllocMinI
d_AllocMinI_8 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 -> ()
d_AllocMinI_8 = erased
-- Once.CCC.Machine.AllocMin.AllocMinTrace
d_AllocMinTrace_26 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] -> ()
d_AllocMinTrace_26 = erased

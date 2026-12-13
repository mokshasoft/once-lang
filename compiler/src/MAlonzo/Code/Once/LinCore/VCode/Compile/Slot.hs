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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Slot where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties

-- Once.LinCore.VCode.Compile.Slot.slot-colour
d_slot'45'colour_14 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_slot'45'colour_14 v0 v1 ~v2 = du_slot'45'colour_14 v0 v1
du_slot'45'colour_14 ::
  Integer -> Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_slot'45'colour_14 v0 v1
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8814''8658''8805'_3044
      (coe v1) (coe v0)
-- Once.LinCore.VCode.Compile.Slot.slot
d_slot_24 :: Integer -> Integer -> Integer -> Integer
d_slot_24 v0 v1 v2
  = coe
      addInt
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v2 v0))
      (coe v1)
-- Once.LinCore.VCode.Compile.Slot.slot-inj
d_slot'45'inj_40 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_slot'45'inj_40 = erased
-- Once.LinCore.VCode.Compile.Slot.slot-apart
d_slot'45'apart_64 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_slot'45'apart_64 = erased
-- Once.LinCore.VCode.Compile.Slot.slot-nz
d_slot'45'nz_84 ::
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_slot'45'nz_84 = erased
-- Once.LinCore.VCode.Compile.Slot.slot-above
d_slot'45'above_98 ::
  Integer ->
  Integer -> Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_slot'45'above_98 ~v0 v1 ~v2 = du_slot'45'above_98 v1
du_slot'45'above_98 ::
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_slot'45'above_98 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
      (coe
         MAlonzo.Code.Data.Nat.Properties.du_m'8804'm'43'n_3624 (coe v0))
-- Once.LinCore.VCode.Compile.Slot.slot-past
d_slot'45'past_114 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_slot'45'past_114 = erased
-- Once.LinCore.VCode.Compile.Slot.slot-fit
d_slot'45'fit_132 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_slot'45'fit_132 v0 v1 v2 ~v3 ~v4 v5
  = du_slot'45'fit_132 v0 v1 v2 v5
du_slot'45'fit_132 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_slot'45'fit_132 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
      (coe
         MAlonzo.Code.Data.Nat.Properties.du_'43''45'mono'691''45''60'_3714
         (coe v1)
         (coe
            MAlonzo.Code.Data.Nat.Properties.du_'8760''45'mono'737''45''60'_5250
            (coe v0) (coe v3) (coe du_slot'45'colour_14 (coe v0) (coe v2))))

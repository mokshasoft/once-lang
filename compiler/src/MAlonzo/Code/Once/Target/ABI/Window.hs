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

module MAlonzo.Code.Once.Target.ABI.Window where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Properties
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.String.Properties
import qualified MAlonzo.Code.Once.Spec.ABI
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Target.ABI
import qualified MAlonzo.Code.Once.Target.Arch
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.Target.ABI.Window.needs-of
d_needs'45'of_8 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer
d_needs'45'of_8 v0 v1
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> case coe v1 of
                    MAlonzo.Code.Once.Spec.Name.C_canonical_12 v6
                      -> coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe
                              MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
                              (coe
                                 MAlonzo.Code.Data.List.Properties.du_'8801''45'dec_60
                                 (coe MAlonzo.Code.Data.String.Properties.d__'8799'__54) (coe v4)
                                 (coe v6)))
                           (coe v5) (coe d_needs'45'of_8 (coe v3) (coe v1))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.ABI.Window.rooms-of
d_rooms'45'of_18 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer
d_rooms'45'of_18 v0 v1 v2
  = coe
      addInt
      (coe
         MAlonzo.Code.Once.Spec.ABI.d_call'45'words_68
         (coe MAlonzo.Code.Once.Target.ABI.d_convention_10 (coe v0)))
      (coe v1 v2)
-- Once.Target.ABI.Window.reserved-at
d_reserved'45'at_34 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_reserved'45'at_34 v0 v1 ~v2 ~v3 v4
  = du_reserved'45'at_34 v0 v1 v4
du_reserved'45'at_34 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_reserved'45'at_34 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
      (coe
         addInt
         (coe
            MAlonzo.Code.Once.Spec.ABI.d_call'45'words_68
            (coe MAlonzo.Code.Once.Target.ABI.d_convention_10 (coe v0)))
         (coe v1 v2))

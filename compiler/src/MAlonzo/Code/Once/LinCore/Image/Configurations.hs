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

module MAlonzo.Code.Once.LinCore.Image.Configurations where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.Image.Configurations._.LTy
d_LTy_78 a0 a1 = ()
-- Once.LinCore.Image.Configurations._.MV
d_MV_786 a0 a1 a2 = ()
-- Once.LinCore.Image.Configurations.fsz
d_fsz_950 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer
d_fsz_950 ~v0 ~v1 = du_fsz_950
du_fsz_950 :: Integer
du_fsz_950 = coe (1 :: Integer)
-- Once.LinCore.Image.Configurations.Sh
d_Sh_952 a0 a1 = ()
data T_Sh_952
  = C__'8739'__962 [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
                   [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
-- Once.LinCore.Image.Configurations.Sh.env
d_env_958 ::
  T_Sh_952 -> [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_env_958 v0
  = case coe v0 of
      C__'8739'__962 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.Sh.ops
d_ops_960 ::
  T_Sh_952 -> [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_ops_960 v0
  = case coe v0 of
      C__'8739'__962 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.Stk
d_Stk_964 a0 a1 a2 = ()
data T_Stk_964
  = C_'91''93''738'_966 |
    C__'8759''738'__972 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
                        T_Stk_964
-- Once.LinCore.Image.Configurations.Slots
d_Slots_974 a0 a1 a2 = ()
data T_Slots_974
  = C_'91''93''7497'_976 |
    C_vw_982 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
             T_Slots_974 |
    C_ln_990 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
             MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 T_Slots_974
-- Once.LinCore.Image.Configurations.see
d_see_996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Slots_974 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_see_996 ~v0 ~v1 ~v2 ~v3 v4 = du_see_996 v4
du_see_996 ::
  T_Slots_974 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
du_see_996 v0
  = case coe v0 of
      C_vw_982 v3 v4 -> coe v3
      C_ln_990 v4 v5 v6
        -> coe MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v4 v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.tailˢ
d_tail'738'_1008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Slots_974 -> T_Slots_974
d_tail'738'_1008 ~v0 ~v1 ~v2 ~v3 v4 = du_tail'738'_1008 v4
du_tail'738'_1008 :: T_Slots_974 -> T_Slots_974
du_tail'738'_1008 v0
  = case coe v0 of
      C_vw_982 v3 v4 -> coe v4
      C_ln_990 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.seeAt
d_seeAt_1018 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  T_Slots_974 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_seeAt_1018 ~v0 ~v1 ~v2 v3 v4 v5 = du_seeAt_1018 v3 v4 v5
du_seeAt_1018 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  T_Slots_974 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
du_seeAt_1018 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v5
        -> coe du_see_996 (coe v2)
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v5
        -> case coe v0 of
             (:) v6 v7
               -> coe
                    du_seeAt_1018 (coe v7) (coe v5) (coe du_tail'738'_1008 (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.Cfg
d_Cfg_1028 a0 a1 a2 = ()
data T_Cfg_1028 = C__'8741'__1040 T_Slots_974 T_Stk_964
-- Once.LinCore.Image.Configurations.Cfg.envs
d_envs_1036 :: T_Cfg_1028 -> T_Slots_974
d_envs_1036 v0
  = case coe v0 of
      C__'8741'__1040 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.Cfg.opds
d_opds_1038 :: T_Cfg_1028 -> T_Stk_964
d_opds_1038 v0
  = case coe v0 of
      C__'8741'__1040 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.start
d_start_1042 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  T_Cfg_1028
d_start_1042 ~v0 ~v1 = du_start_1042
du_start_1042 :: T_Cfg_1028
du_start_1042
  = coe
      C__'8741'__1040
      (coe
         C_vw_982 (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990)
         (coe C_'91''93''7497'_976))
      (coe
         C__'8759''738'__972
         (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990)
         (coe C_'91''93''738'_966))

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
d_fsz_954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer
d_fsz_954 ~v0 ~v1 = du_fsz_954
du_fsz_954 :: Integer
du_fsz_954 = coe (1 :: Integer)
-- Once.LinCore.Image.Configurations.Sh
d_Sh_956 a0 a1 = ()
data T_Sh_956
  = C__'8739'__966 [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
                   [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
-- Once.LinCore.Image.Configurations.Sh.env
d_env_962 ::
  T_Sh_956 -> [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_env_962 v0
  = case coe v0 of
      C__'8739'__966 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.Sh.ops
d_ops_964 ::
  T_Sh_956 -> [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_ops_964 v0
  = case coe v0 of
      C__'8739'__966 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.Stk
d_Stk_968 a0 a1 a2 = ()
data T_Stk_968
  = C_'91''93''738'_970 |
    C__'8759''738'__976 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
                        T_Stk_968
-- Once.LinCore.Image.Configurations.Slots
d_Slots_978 a0 a1 a2 = ()
data T_Slots_978
  = C_'91''93''7497'_980 |
    C_vw_986 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
             T_Slots_978 |
    C_ln_994 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
             MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 T_Slots_978
-- Once.LinCore.Image.Configurations.see
d_see_1000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Slots_978 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_see_1000 ~v0 ~v1 ~v2 ~v3 v4 = du_see_1000 v4
du_see_1000 ::
  T_Slots_978 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
du_see_1000 v0
  = case coe v0 of
      C_vw_986 v3 v4 -> coe v3
      C_ln_994 v4 v5 v6
        -> coe MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v4 v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.tailˢ
d_tail'738'_1012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Slots_978 -> T_Slots_978
d_tail'738'_1012 ~v0 ~v1 ~v2 ~v3 v4 = du_tail'738'_1012 v4
du_tail'738'_1012 :: T_Slots_978 -> T_Slots_978
du_tail'738'_1012 v0
  = case coe v0 of
      C_vw_986 v3 v4 -> coe v4
      C_ln_994 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.seeAt
d_seeAt_1022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  T_Slots_978 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_seeAt_1022 ~v0 ~v1 ~v2 v3 v4 v5 = du_seeAt_1022 v3 v4 v5
du_seeAt_1022 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  T_Slots_978 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
du_seeAt_1022 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v5
        -> coe du_see_1000 (coe v2)
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v5
        -> case coe v0 of
             (:) v6 v7
               -> coe
                    du_seeAt_1022 (coe v7) (coe v5) (coe du_tail'738'_1012 (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.Cfg
d_Cfg_1032 a0 a1 a2 = ()
data T_Cfg_1032 = C__'8741'__1044 T_Slots_978 T_Stk_968
-- Once.LinCore.Image.Configurations.Cfg.envs
d_envs_1040 :: T_Cfg_1032 -> T_Slots_978
d_envs_1040 v0
  = case coe v0 of
      C__'8741'__1044 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.Cfg.opds
d_opds_1042 :: T_Cfg_1032 -> T_Stk_968
d_opds_1042 v0
  = case coe v0 of
      C__'8741'__1044 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.start
d_start_1046 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  T_Cfg_1032
d_start_1046 ~v0 ~v1 = du_start_1046
du_start_1046 :: T_Cfg_1032
du_start_1046
  = coe
      C__'8741'__1044
      (coe
         C_vw_986 (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990)
         (coe C_'91''93''7497'_980))
      (coe
         C__'8759''738'__976
         (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_990)
         (coe C_'91''93''738'_970))

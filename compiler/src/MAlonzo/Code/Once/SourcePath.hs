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

module MAlonzo.Code.Once.SourcePath where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Show
import qualified MAlonzo.Code.Data.String.Base

-- Once.SourcePath.Former
d_Former_4 = ()
data T_Former_4
  = C_f'45'lam_6 | C_f'45'app_8 | C_f'45'effApp_10 | C_f'45'pair_12 |
    C_f'45'fst_14 | C_f'45'snd_16 | C_f'45'inl_18 | C_f'45'inr_20 |
    C_f'45'case_22 | C_f'45'absurd_24 | C_f'45'let_26 | C_f'45'num_28 |
    C_f'45'liftMorphism_30 | C_f'45'morphApp_32 | C_f'45'comp_34 |
    C_f'45'copair_36 | C_f'45'fork_38 | C_f'45'curry_40 |
    C_f'45'cata_42 | C_f'45'ana_44 | C_f'45'loop_46
-- Once.SourcePath.Step
d_Step_48 = ()
data T_Step_48 = C_step_58 T_Former_4 Integer
-- Once.SourcePath.Step.former
d_former_54 :: T_Step_48 -> T_Former_4
d_former_54 v0
  = case coe v0 of
      C_step_58 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.SourcePath.Step.child
d_child_56 :: T_Step_48 -> Integer
d_child_56 v0
  = case coe v0 of
      C_step_58 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.SourcePath.SrcPath
d_SrcPath_60 = ()
data T_SrcPath_60
  = C_at_70 MAlonzo.Code.Agda.Builtin.String.T_String_6 [T_Step_48]
-- Once.SourcePath.SrcPath.def
d_def_66 ::
  T_SrcPath_60 -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_def_66 v0
  = case coe v0 of
      C_at_70 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.SourcePath.SrcPath.rsteps
d_rsteps_68 :: T_SrcPath_60 -> [T_Step_48]
d_rsteps_68 v0
  = case coe v0 of
      C_at_70 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.SourcePath.unplaced
d_unplaced_72 :: T_SrcPath_60
d_unplaced_72
  = coe
      C_at_70 (coe ("?" :: Data.Text.Text))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.SourcePath._▸_
d__'9656'__74 :: T_SrcPath_60 -> T_Step_48 -> T_SrcPath_60
d__'9656'__74 v0 v1
  = case coe v0 of
      C_at_70 v2 v3
        -> coe
             C_at_70 (coe v2)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.SourcePath.showFormer
d_showFormer_82 ::
  T_Former_4 -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showFormer_82 v0
  = case coe v0 of
      C_f'45'lam_6 -> coe ("lam" :: Data.Text.Text)
      C_f'45'app_8 -> coe ("app" :: Data.Text.Text)
      C_f'45'effApp_10 -> coe ("effApp" :: Data.Text.Text)
      C_f'45'pair_12 -> coe ("pair" :: Data.Text.Text)
      C_f'45'fst_14 -> coe ("fst" :: Data.Text.Text)
      C_f'45'snd_16 -> coe ("snd" :: Data.Text.Text)
      C_f'45'inl_18 -> coe ("inl" :: Data.Text.Text)
      C_f'45'inr_20 -> coe ("inr" :: Data.Text.Text)
      C_f'45'case_22 -> coe ("case" :: Data.Text.Text)
      C_f'45'absurd_24 -> coe ("absurd" :: Data.Text.Text)
      C_f'45'let_26 -> coe ("let" :: Data.Text.Text)
      C_f'45'num_28 -> coe ("num" :: Data.Text.Text)
      C_f'45'liftMorphism_30 -> coe ("liftMorphism" :: Data.Text.Text)
      C_f'45'morphApp_32 -> coe ("morphApp" :: Data.Text.Text)
      C_f'45'comp_34 -> coe ("comp" :: Data.Text.Text)
      C_f'45'copair_36 -> coe ("copair" :: Data.Text.Text)
      C_f'45'fork_38 -> coe ("fork" :: Data.Text.Text)
      C_f'45'curry_40 -> coe ("curry" :: Data.Text.Text)
      C_f'45'cata_42 -> coe ("cata" :: Data.Text.Text)
      C_f'45'ana_44 -> coe ("ana" :: Data.Text.Text)
      C_f'45'loop_46 -> coe ("loop" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.SourcePath.showPath
d_showPath_84 ::
  T_SrcPath_60 -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showPath_84 v0
  = case coe v0 of
      C_at_70 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20 v1
             (coe
                MAlonzo.Code.Data.List.Base.du_foldr_216
                (coe
                   (\ v3 v4 ->
                      coe
                        MAlonzo.Code.Data.String.Base.d__'43''43'__20 v4
                        (coe
                           MAlonzo.Code.Data.String.Base.d__'43''43'__20
                           ("/" :: Data.Text.Text)
                           (coe
                              MAlonzo.Code.Data.String.Base.d__'43''43'__20
                              (d_showFormer_82 (coe d_former_54 (coe v3)))
                              (coe
                                 MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                 ("." :: Data.Text.Text)
                                 (coe
                                    MAlonzo.Code.Data.Nat.Show.d_show_56 (d_child_56 (coe v3))))))))
                (coe ("" :: Data.Text.Text)) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
